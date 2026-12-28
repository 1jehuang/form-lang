# Live Niri desktop in Form KVM

From a graphical session on the prepared x86-64 Linux host, run as your ordinary user:

```sh
python3 -B scripts/kernel/niri_desktop.py
```

The GTK window shows a **live guest**, not a recording. Wait for the Foot prompt
below Waybar. Try `form --check /double.form` (two affine proofs), `ls`, or
`nano hello.txt`. In Nano, **Ctrl+O**, **Enter** writes and **Ctrl+X** exits.
The first terminal owns the session. Type `exit 0` there to shut down cleanly.
Closing the viewer also ends the session, including any unsaved editor buffers.

| Guest keys | Action |
| --- | --- |
| Alt+Enter | Open another Foot terminal |
| Alt+1, Alt+2 | Switch Niri workspaces |
| Alt+Left, Alt+Right | Focus the adjacent column |
| Alt+B | Open Form Help, a local Qt Wayland HTML viewer |
| Tab, Enter in help | Follow a link. Ctrl+[ and Ctrl+] go back and forward |
| Alt+Q | Close the focused guest window |

The guest uses a US keyboard and a fixed 1280×800 software display. Resize the
host window to scale the view. Input is physical Linux keycodes, pointer motion,
buttons and discrete wheel events inside the viewer. Host-reserved shortcuts
may not reach it. There is no clipboard, IME, audio, GPU or device forwarding.
The [help viewer](FORM-BROWSER.md) browses bundled pages, not the web.

## Optional private workspace

The default guest is disposable. For a cold reopen, supply a dedicated,
absolute, user-owned `0700` directory, not your home. It must be empty or
contain only its existing `form.volume`. No symlinks. For example:

```sh
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-/tmp}/niri-work.XXXXXXXX")
python3 -B scripts/kernel/niri_desktop.py --volume "$work"
# In Foot: nano hello.txt, save it, then exit 0
python3 -B scripts/kernel/niri_desktop.py --volume "$work"
# In Foot: cat hello.txt
```

The shell starts in `/persist` when a volume is supplied. Only that subtree
persists, not `$HOME`. The directory is **not** a host mount. The existing
[volume contract](RESIDENT.md#job-limits-and-grants) applies: a 64 MiB
snapshot including metadata, a stable private path and an exclusive writer.
Successful syncs can publish earlier. A zero-status guest exit commits, a
nonzero exit does not perform the final commit. Keep the directory for the
next invocation, outside temporary space for longer-lived work. Never put
secrets in this test image or the workspace.

## Boundary and dependencies

This is an **untrusted user-space test tool**, not a verified display driver,
a new kernel adapter or a physical laptop boot. The existing
[session fixture](../scripts/kernel/test_niri_session.py) stages a private
`newc` archive with public system software, fixed project fixtures and a fresh
X cookie. No host home, display socket, bus, credential, source tree or network
endpoint is bound to the guest. The host GTK window uses the host display only
for presentation and input. Its subprocess receives the fixture's clean
environment. Inside the VM, Niri runs its winit backend on authenticated
Xvfb with TCP disabled. Foot, Waybar and Form Help are Wayland clients.

* The ordinary `.lake/serverless/form-kernel --kvm` launcher runs one vCPU
  with 3072 MiB, 360000 ticks and a one-hour wall limit. Earlier limits win.
* `--input-bytes` grants 16 MiB rounded down to whole six-byte events on a
  private nonblocking pipe. `127.0.0.2:1` is the [single-use guest input
  ABI](RESIDENT.md#supplying-a-job), not a host listener. No `--allow-tcp`.
  Only the live fixture enables XTEST. The [guest probe](../scripts/kernel/niri_desktop_probe.c)
  validates records before injecting events into that private X server.
* XDamage triggers readback. The probe sends an initial full screen, then
  zlib-compressed changed row spans on stdout. The [viewer](../scripts/kernel/niri_desktop.py)
  bounds strip dimensions and decompression against the fixed surface.
  Combined stdout/stderr has a 512 MiB job limit. Software rendering and
  full-screen changes can be slow. There is no frame-rate guarantee.

This uses the existing Jstack Niri test environment, including `/dev/kvm`,
`form`, `.lake/serverless/{form-kernel,ToolService}`, GNU cpio, Xvfb, Niri,
Waybar and its Jstack helper, Foot, Liberation fonts, Mesa software rendering,
Nano and terminfo. The host also needs Python with PyGObject GTK 3 and Cairo,
C/C++ toolchains, X11/XTest/XDamage and zlib headers and libraries, pkg-config,
Qt 6 Widgets and the Qt Wayland plugins. Nothing is installed or fetched by
the tool. It builds the user-space probes inside a private temporary directory.

## Checks

```sh
python3 -B scripts/kernel/test_niri_desktop.py -v
python3 -B scripts/kernel/test_niri_session.py -v
```

The first test suite needs `xdotool` and Pillow with XCB support. It starts a
**second, independently authenticated Xvfb** for the GTK window. It never
uses the user's display for automated typing or screen capture. It drives
real keys through the window, checks fresh true-color shell responses and a
Foot SGR mouse press/release, edits a random value in Nano, navigates help,
switches workspaces and checks a Form example in another terminal. A cold
GUI boot must render the saved value without retyping it and return the typed
exit status. Rejection cases include unsafe volume paths, malformed and short
input, invalid strip bounds and excess decompressed output. The second suite
retains native/KVM screenshot parity and its negative controls. These are
observations about this setup, not machine-checked isolation or timing proofs.
