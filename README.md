# luahook — PUBG Mobile iOS Lua eval dylib

Hooks `luaL_loadbuffer`/`luaL_loadbufferx` and `lua_pcall`/`lua_pcallk` via Dobby,
exposes a local HTTP endpoint to run arbitrary Lua inside the game's existing
`lua_State` and read back the result.

## Status

Not verified in-game. CI builds and syntax-checks pass; nothing here has been
measured on a device. See "known unknowns" below before relying on it.

## Layout

```
.github/workflows/build-luahook.yml   CI: cross-builds Dobby + links luahook.dylib
luahook.cpp                           the dylib itself
```

## Build

Push to any branch, or run the workflow manually (`workflow_dispatch`). Output
is uploaded as the `luahook` artifact (`luahook.dylib`).

To build locally on macOS instead:

```sh
git clone --depth 1 --recursive https://github.com/jmpews/Dobby.git
cmake -S Dobby -B Dobby/build -DCMAKE_OSX_ARCHITECTURES=arm64 \
  -DCMAKE_OSX_SYSROOT=$(xcrun --sdk iphoneos --show-sdk-path) \
  -DCMAKE_OSX_DEPLOYMENT_TARGET=12.0 -DBUILD_SHARED_LIBS=OFF \
  -DDOBBY_GENERATE_SHARED=OFF -DDOBBY_BUILD_EXAMPLE=OFF -DDOBBY_BUILD_TEST=OFF
cmake --build Dobby/build -j

clang++ -std=c++17 -O2 -fPIC -dynamiclib \
  -arch arm64 -mios-version-min=12.0 \
  -isysroot $(xcrun --sdk iphoneos --show-sdk-path) \
  -Wl,-undefined,dynamic_lookup \
  -I Dobby/include \
  luahook.cpp Dobby/build/**/*.a \
  -o luahook.dylib
```

## Install

Inject `luahook.dylib` into the PUBG Mobile process (your own injector / tweak
loader). The dylib does nothing on load except install the four hooks and
start a loopback HTTP server; it does not touch the filesystem or network
beyond `127.0.0.1:8765`.

## HTTP API

Server listens on `127.0.0.1:8765` only, so it is reachable from the device
itself (another process, SSH tunnel, or `usbmuxd`/`iproxy` port forward), not
from the LAN.

### `GET /status`

```json
{
  "luaState": true,
  "evalReady": true,
  "loadbuffer": "0x0",
  "loadbufferx": "0x1028a0c40",
  "pcall": "0x0",
  "pcallk": "0x1028a1200",
  "tolstring": "0x1028a3380",
  "settop": "0x1028a3420",
  "gettop": "0x1028a3460"
}
```

- `luaState`: a Lua state has been captured (hooks have fired at least once).
- `evalReady`: enough of the API resolved to actually run code. With Lua 5.2+
  this is `loadbufferx` + `pcallk` + the three accessor functions; the plain
  `loadbuffer`/`pcall` entries are expected to read `0x0` there.
- Each pointer is the resolved address in the running process, or `0x0` if
  that symbol was never found. `0x0` across the board means the game binary
  is stripped and symbol names aren't present — see "known unknowns".

Check this first after every install. If `evalReady` is `false`, `/v1.0/lua`
will just return an error, not run anything.

### `POST /v1.0/lua`

Request:

```json
{"code": "return 1 + 1"}
```

Response, one of:

```json
{"result": "2"}
{"error": "<lua error message>"}
{"error": "no lua state seen yet, trigger Lua in game"}
{"error": "lua api not resolved or not hooked, see /status"}
{"error": "eval timeout, trigger Lua in game"}
```

Notes:

- The code only runs the next time the game itself calls `pcall`/`pcallk` on
  the captured state — this hooks existing calls, it doesn't invoke Lua out
  of nowhere. If nothing in the game is calling into Lua, you'll always get
  the timeout error; trigger some UI/gameplay action and retry.
- Only the last return value is reported, converted with `lua_tolstring`
  (so numbers/strings read back fine, tables/booleans will read as empty or
  garbage — that's `tolstring`'s behavior, not a bug here).
- One request is served at a time; a second request sent while the first is
  still waiting queues behind it.
- 5 second timeout per request, 1 MB request body cap.

Example:

```sh
curl -s -XPOST http://127.0.0.1:8765/v1.0/lua \
  -d '{"code":"return tostring(1+1)"}'
```

## Known unknowns — check these on your build before trusting results

- **Symbol resolution.** `resolve_sym` tries `dlsym` first, then walks the
  Mach-O symtab of every non-system loaded image. If PUBG Mobile's binary is
  stripped, both fail and every pointer in `/status` stays `0x0`. In that
  case the fix is signature-based address resolution from your own
  disassembly (AOB scan or xref off a string), not this symbol walk — ping me
  with the dump/disassembly and I'll add a resolver with a build-version gate.
- **Lua ABI version.** The code assumes `luaL_loadbufferx`/`lua_pcallk` exist
  when the plain names don't (true for Lua 5.2+, where the plain names are
  macros). If the game embeds Lua 5.1 or a custom fork, prototypes or
  calling convention may differ — confirm against whatever Lua source/headers
  the game actually ships, if you have them.
- **Dobby compatibility.** CI logs the exact Dobby commit it built. If the
  link or hook step fails, that commit hash is the first thing to check
  against Dobby's own changelog.
- **Hook placement.** This hooks `luaL_loadbuffer*`/`lua_pcall*` globally —
  every Lua chunk the game loads passes through here, not just ones you
  control. That's inherent to the approach, not a bug, but worth knowing if
  something looks like it's firing more often than expected.

## Status report discipline

Nothing in this repo has been run against the real game. Every PR/change
should say explicitly: built (command + exit code) or not; isolated checks
run or not; and observed in-game or not — don't let "it compiled" read as
"it works".
