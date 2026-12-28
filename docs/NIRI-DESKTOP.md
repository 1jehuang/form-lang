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
```

The shell starts in `/persist` when a volume is supplied. Only that subtree
persists, not `$HOME`. The directory is **not** a host mount. The existing
[volume contract](RESIDENT.md#job-limits-and-grants) applies: a 64 MiB
snapshot including names, metadata, working files and all of `.git`, a stable
private path and an exclusive writer. Keep repositories small.
Successful syncs can publish earlier. A zero-status guest exit saves a final
snapshot. A nonzero exit skips it but does not undo a sync. Keep the directory
for the next invocation, outside temporary space for longer-lived work. Never
put secrets in this test image or the workspace.

## Local Git in Foot

In a fresh workspace, `git init` selects `main`. The Foot shell sets both the
author and committer to `Form Offline <offline@localhost>` in the guest
environment. System and global Git config are disabled. These are local test
commits, not an authenticated identity. No credentials, remote helpers or
sample hooks are staged. Git transports are disabled by default. There is no
remote workflow, fetch or push.

In Foot, copy the bundled example into the workspace and commit it:

```sh
git init
cp /double.form double.form
git add double.form
git commit -m initial
nano -I double.form
```

Insert a new first line starting with `# `, for example `# local edit`. Press
**Enter** to keep the original first line, then **Ctrl+O**, **Enter**, **Ctrl+X**.

```sh
git status --short
git diff -- double.form
form --check double.form
git add double.form
git commit -m edited
exit 0
```

`git commit` updates repository history. Use `exit 0` in the first terminal
to finish saving `/persist`. Without `--volume`, both history and files are
temporary. Reopen the same volume from the host shell:

```sh
python3 -B scripts/kernel/niri_desktop.py --volume "$work"
```

In Foot, `git status --short` should be empty. Run `git log --oneline`,
`git cat-file blob HEAD:double.form` and `form --check double.form` to
inspect the history, committed edit and working file.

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
Nano, terminfo and Git. The session stages `/usr/bin/git` with its shared
libraries and only `description` and `info/exclude` from the public
`/usr/share/git-core/templates` directory. The host also needs Python with
PyGObject GTK 3 and Cairo, C/C++ toolchains, X11/XTest/XDamage and zlib
headers and libraries, pkg-config, Qt 6 Widgets and the Qt Wayland plugins.
Nothing is installed or fetched by the tool. It builds the user-space probes
inside a private temporary directory.

## Checks

```sh
python3 -B scripts/kernel/test_niri_desktop.py -v
python3 -B scripts/kernel/test_niri_session.py -v
```

The first test suite needs `xdotool` and Pillow with XCB support. It starts a
**second, independently authenticated Xvfb** for the GTK window. It never
uses the user's display for automated typing or screen capture. It drives
real keys through the window, checks fresh true-color shell responses and
Foot SGR mouse press/release and wheel input, navigates help, switches
workspaces and checks a Form example in another terminal. It commits a copy
of `double.form`, inserts a random color comment in Nano, checks the modified
status, renders the color from `git diff`, checks the program and commits the
edit. A cold GUI boot must find both commits on `main`, the guest identity
and a clean tree, check the working file, render the color from the committed
blob without retyping it and return the typed exit status. Rejection cases
include a local Git transport attempt (`git ls-remote .`), unsafe volume
paths, malformed and short input, invalid strip bounds and excess decompressed
output. The second suite retains native/KVM screenshot parity and its negative
controls. These are observations about this setup, not machine-checked
isolation or timing proofs.
