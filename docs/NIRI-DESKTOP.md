# Live Niri desktop in Form KVM

From a graphical session on the prepared x86-64 Linux host, run as your
ordinary user. On first use or after a kernel source change, first build
the [checked launcher and ToolService](RESIDENT.md#linux-applications)
with `scripts/kernel/build.sh form-kernel`. No installation or reboot is required.

```sh
python3 -B scripts/kernel/niri_desktop.py
```

The GTK window shows a **live guest**, not a recording. Wait for the Foot prompt
below Waybar. Try `form --check --kind rows /double.form` (two affine proofs), `ls`, or
`nano hello.txt`. In Nano, **Ctrl+O**, **Enter** writes and **Ctrl+X** exits.
The first terminal owns the session. Type `exit 0` there to shut down cleanly.
Closing the viewer also ends the session, including any unsaved editor buffers.

The first shell opens on the left. **Alt+B** puts Help alongside it in a
second column. The black, gapless desktop uses a fixed **1800×1125** software
display, the logical size of a 2880×1800 XPS panel at 1.6×. It does not drive
the physical panel or render at its full pixel density. Resize the host
window to scale the view. GTK uses desktop OpenGL 3.2 on the **host**
when available, updating only damaged rows after the initial upload.
The title shows the renderer or the reason for falling back to Cairo.
Host GL can itself be software. Niri and its applications still render
in software inside Form. The guest uses its own [profile](../scripts/kernel/niri_style.py)
and the staged Liberation Mono font, not a copy of a personal desktop.

Waybar's 20px panel shows the guest UTC clock and Jstack workspace indicator
on the left. Click that indicator for Niri's overview or scroll on it to
switch workspaces. The centered tabs come from live Wayland windows via
`wlr/taskbar`, not a list of launchers. Click a tab to focus its window or
right-click to toggle maximization.
The right side identifies the offline storage mode and has **+ Foot**,
**Jcode** and **Help** launchers. The storage label does not indicate
whether edits are saved.

| Guest keys | Action |
| --- | --- |
| Alt+Enter | Open another Foot terminal |
| Alt+J | Open the installed Jcode TUI in its own Foot window and Waybar tab |
| Alt+1, Alt+2 | Switch Niri workspaces |
| Alt+Shift+1, Alt+Shift+2 | Move the focused window to that workspace |
| Alt+Left, Alt+Right | Focus the adjacent column |
| Alt+Shift+Left, Alt+Shift+Right | Move the focused column |
| Alt+R | Cycle column widths: one third, half, two thirds |
| Alt+F, Alt+Shift+F | Toggle a maximized column or a fullscreen window |
| Alt+Space | Toggle Niri's overview |
| Alt+W | Open [Form Browser](../browser/README.md), the native engine with tabs, a field guide and a notebook |
| Alt+B | Open Form Help, a local Qt Wayland HTML viewer |
| Tab, Enter in either browser | Follow a link. Ctrl+[ and Ctrl+] go back and forward |
| Alt+Q | Close the focused guest window |

The guest uses a US keyboard. Input is physical Linux keycodes, pointer motion,
buttons and wheel events inside the viewer. GTK touchpad deltas accumulate
into vertical and horizontal wheel clicks. Host-reserved shortcuts may
not reach it. There is no clipboard, IME, GPU or device forwarding.
The [help viewer](FORM-BROWSER.md) browses bundled pages. For your own
guest HTML, run `form-browser index.html` from the directory containing
your site or use the packaged **Lynx** text browser. Try this in Foot:

```sh
echo '<a href="notes.html">My notes</a>' > index.html
echo '<h1>Guest notes</h1>' > notes.html
lynx index.html
```

Press **Enter** to follow the link, **Left** to go back and **Q**, **Y**
to quit. Edit `notes.html` with Nano and run `lynx -dump notes.html` to
check the text. Running `lynx` with no arguments opens the bundled help.
The desktop has no external TCP grant or host browser profile.
**Alt+J** and the **Jcode** button start ordinary Jcode, not a demo. It opens
in the guest's temporary home. Updates and telemetry are disabled. Guest
Foot sets `JCODE_THEME=dark` to match its black background. This avoids a
startup color query whose late reply could appear as typed input and skip
the first-run card. Use **Alt+Q** to close that window
without attempting sign-in. Local commands such as `jcode --version` and
`jcode memory stats` also work from the shell.

To rehearse navigation without a login, separately run
`jcode --no-update --no-selfdev --onboarding-sim` in Foot.
Use **Tab** and **Shift+Tab** to move between the synthetic welcome cards.
On the summary card the arrow keys move the highlight, not the page.
This tests terminal interaction, not a model turn or a real sign-in.
No model or credentials are supplied.

## Optional page import and audio

The normal command grants neither permission. These are separate **host**
options, not commands in Foot:

```sh
python3 -B scripts/kernel/niri_desktop.py --https https://example.com/
python3 -B scripts/kernel/niri_desktop.py --audio
```

* **Import:** once the desktop appears, press **Ctrl+Alt+H** in the host
  window. Only this shortcut requests a fetch. It contacts the selected
  public site through a [separate Form KVM job](XPS-HTTPS.md). Wait for
  **Queued /tmp/web.html** in the title and try `lynx /tmp/web.html` in
  Foot. Queued means sent to the input queue, not a confirmed file write.
  Repeat the shortcut to refresh. Only the root URL is allowed, with
  certificate verification, no redirects and at most 64 KiB. The guest
  cannot choose another URL or request a connection. It receives untrusted
  page bytes, never key events derived from the page. The receiver checks
  length and CRC before replacing that one file. It never automatically
  opens the page. Import requires a disposable desktop and cannot be used
  with `--volume`. This is not general browsing or native Wi-Fi.
* **Playback:** use `play clip.raw` on a regular guest file containing
  headerless, signed 16-bit little-endian stereo PCM at 48 kHz, no more
  than 60 seconds. Do not feed compressed formats or arbitrary files to
  the player. This permits **any** guest program to send samples to the
  host's default PipeWire output via `pw-cat`. The host limits peak sample
  magnitude to 1/16 full scale before any downstream amplification and
  drops whole packets on congestion. It does not change the mixer or
  record audio. This is not a general application audio server or a
  native SoundWire driver.

## Run and replay an offline Jcode tool call

In the first Foot of a **fresh disposable guest**, try the following. Use
the guest only, not your host shell. The packaged Jcode runs a Bash tool,
compiles the bundled `/probe.form`, links it and executes it. The endpoint
is the guest's [fixed test service](../scripts/kernel/ToolService.form),
not a model. It requests one specific build regardless of the prompt. This
is a functional test of the tool path, not a verified build of the probe.

```sh
cd /tmp
export LMSTUDIO_BASE_URL=http://127.0.0.1:1234/v1 LMSTUDIO_API_BASE=http://127.0.0.1:1234/v1
extra=
[[ $(jcode run --help) == *--no-serverless* ]] && extra=--no-serverless
/srv | (read -r start && [[ $start == READY ]] &&
  jcode run --no-update $extra --provider lmstudio -m local --tools bash --json \
    'Build the local Form probe for Orbit' </dev/null >/dev/null &&
  read -r end && [[ $end == DONE ]] && ./unit)
```

`FORM PROBE PASS` comes from rerunning the binary after the service accepts
the tool result. To inspect the new session, run this in the same terminal:

```sh
jcode replay --no-selfdev --no-update --export $HOME/.jcode/sessions/*.json | grep '"text"'
jcode replay --no-selfdev --no-update $HOME/.jcode/sessions/*.json
```

The export shows the request and the fixed reply `FORM GUEST`. The player
shows the request and the Bash tool call. The final streamed reply may not
stay visible in playback. Press **Q** to return to Foot. The session and
build files disappear when the guest exits. No external service or host
Jcode session is involved.

## Optional private workspace

The default guest is disposable. For a cold reopen, supply a dedicated,
absolute, user-owned `0700` directory, not your home. It must be empty or
contain its existing `form.volume` and at most an unfinished `form.pending`.
No symlinks, hard links, public files or other contents. Both names are
reserved for the monitor. For example:

```sh
work=$(mktemp -d "${JCODE_SCRATCH_DIR:-/tmp}/niri-work.XXXXXXXX")
python3 -B scripts/kernel/niri_desktop.py --volume "$work"
```

The shell starts in `/persist` when a volume is supplied. Only that subtree
persists, not `$HOME`. The directory is **not** a host mount. The existing
[volume contract](RESIDENT.md#job-limits-and-grants) applies: a 64 MiB
snapshot including names, metadata, working files and all of `.git`, a stable
private path and an exclusive writer. Keep repositories small.
After writing your editor buffer, type **`save`** in Foot to checkpoint
the entire workspace without leaving the desktop. This command is installed
only with a volume. It syncs `/persist` and reports success only on an
acknowledged snapshot. A zero-status guest exit saves a final snapshot.
A nonzero exit skips it but does not undo a sync. Keep the directory
for the next invocation, outside temporary space for longer-lived work. Never
put secrets in this test image or the workspace.

If a save fails, do not assume your latest changes are safe. An unfinished
staging file next to a valid commit does not replace it. On the next launch
the monitor takes the exclusive lock, validates the committed file and
discards the staging file. The viewer refuses a pending file on its own.
A damaged commit fails closed. This is **not** the [Btrfs test volume](DESKTOP-STORAGE.md)
and is not attached to the [EFI RAM session](XPS-ARCH.md). For a separate
file-backed Btrfs project with a guest proof checker, use
[the storage session](XPS-STORAGE.md), not `--volume`.

## Bring a Jcode note across boots

The desktop does not persist your Jcode home. You can explicitly export
guest notes to a private workspace instead. In a new `--volume` session,
try this in Foot with a fresh `project.json` filename:

```sh
echo '[{"id":"foot","category":"fact","scope":"global",
  "content":"Orbit uses Form","tags":["offline"],"access_count":0,
  "created_at":"2026-12-19T16:00:00Z","updated_at":"2026-12-19T16:00:00Z"}]' >/tmp/in
jcode memory import --scope global /tmp/in
jcode memory export project.json && save
exit 0
```

Reopen the same `--volume` and run:

```sh
jcode memory stats
jcode memory import --scope global project.json
jcode memory search Orbit
```

Expect zero global memories before the import. Search should then show
`Orbit uses Form`. This is local Jcode keyword search, not a model response.
The JSON export contains the guest's notes in clear text. Use only test
data, not a host profile, personal notes or credentials.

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
form --check --kind rows double.form
git add double.form
git commit -m edited
save
exit 0
```

`git commit` updates repository history. Use `exit 0` in the first terminal
to finish saving `/persist`. Without `--volume`, both history and files are
temporary. Reopen the same volume from the host shell:

```sh
python3 -B scripts/kernel/niri_desktop.py --volume "$work"
```

In Foot, `git status --short` should be empty. Run `git log --oneline`,
`git cat-file blob HEAD:double.form` and `form --check --kind rows double.form` to
inspect the history, committed edit and working file.

## Preview a saved file in another terminal

In the guest Foot window with the reopened project, run:

```sh
preview double.form
```

Press **Alt+2**, then **Alt+Enter** for another Foot. Fetch a temporary
copy in that guest and check it:

```sh
curl -q -fsS --max-time 3 http://127.0.0.1:8080/double.form -o /tmp/read.form &&
  form --check --kind rows /tmp/read.form
```

Edit and write `double.form`, then repeat the fetch. Each GET reopens the
file, so the response reflects the current workspace, **not necessarily
the last checkpoint**. Use `save` to keep edits across boots. **Alt+1**
returns to the server. **Ctrl+C** stops it. Nothing starts on boot.

This is the [same guest-only preview](../scripts/xps/preview/serve.tcl) as
in the [EFI RAM session](XPS-ARCH.md). It serves one regular file of at
most 64 KiB from the current directory. Use a simple `.txt` or `.form`
basename, not a path or symlink. Other guest processes can read the
selected file. Use public test data only. There is no host listener,
external network access or browser policy change.

## Boundary and dependencies

This is an **untrusted user-space test tool**, not a verified display driver,
a new kernel adapter or a physical laptop boot. The existing
[session fixture](../scripts/kernel/test_niri_session.py) stages a private
`newc` archive with public system software, fixed project fixtures and a fresh
X cookie. No host home, display socket, bus, credential, source tree or network
endpoint is bound to the guest. The host GTK window uses the host display only
for presentation and input. Its subprocess receives the fixture's clean
environment. Inside the VM, Niri runs its winit backend on authenticated
Xvfb with TCP disabled. The X11 scale factor sizes winit's initial 1280×800
window to the guest screen. Startup checks the resulting Niri output mode.
Foot, Waybar, Form Browser and Form Help are Wayland clients. The browser
presents its own XRGB frames using Wayland shared memory, without EGL.

* The ordinary `.lake/serverless/form-kernel --kvm` launcher runs one vCPU
  with 3072 MiB, 360000 ticks and a one-hour wall limit. Earlier limits win.
* `--input-bytes` grants 16 MiB rounded down to whole six-byte events on a
  private nonblocking pipe shared with any granted page imports.
  `127.0.0.2:1` is the [single-use guest input
  ABI](RESIDENT.md#supplying-a-job), not a host listener. No `--allow-tcp`.
  Only the live fixture enables XTEST. The [guest probe](../scripts/kernel/niri_desktop_probe.c)
  validates records before injecting events into that private X server.
* XDamage triggers readback. The probe sends an initial full screen, then
  zlib-compressed changed row spans on stdout. The [viewer](../scripts/kernel/niri_desktop.py)
  bounds strip dimensions and decompression against the fixed surface.
  Combined stdout/stderr, including playback, has a 512 MiB job limit. Software rendering and
  full-screen changes can be slow. There is no frame-rate guarantee.

This uses the existing Jstack Niri test environment, including `/dev/kvm`,
`form`, `.lake/serverless/{form-kernel,form-kernel.elf,ToolService}`, GNU cpio, Xvfb, Niri,
Waybar with `wlr/taskbar` and its Jstack helper, Foot with `[colors-dark]`
support, Liberation fonts, Mesa software rendering,
Nano, terminfo, Git, Lynx, Tcl 8.6, curl, `dd`, `script` and, for a persistent
session, `sync`.
The session stages `/usr/bin/git` with its shared
libraries and only `description` and `info/exclude` from the public
`/usr/share/git-core/templates` directory. The host also needs Python with
PyGObject GTK 3 and Cairo, C/C++ toolchains, X11/XTest/XDamage and zlib
headers and libraries, pkg-config, Qt 6 Widgets and the Qt Wayland plugins.
The native browser build needs SDL2, wayland-client, FreeType, libpng,
libjpeg, libwebp and libcurl development files. The guest remains offline.
Nothing is installed. There is no external request unless you grant and
trigger page import. The launcher builds the user-space probes
inside a private temporary directory.

## Checks

```sh
python3 -B scripts/kernel/test_niri_desktop.py -v
python3 -B scripts/kernel/test_niri_gl.py -v
python3 -B scripts/kernel/test_niri_audio.py -v
python3 -B scripts/kernel/test_niri_web.py -v
python3 -B scripts/kernel/test_niri_grants.py -v
python3 -B scripts/xps/test_https_guest.py -v
python3 -B scripts/kernel/test_niri_session.py -v
python3 -B scripts/kernel/test_niri_jcode.py -v
python3 -B scripts/kernel/test_pty_edge.py --kernel .lake/serverless/form-kernel
```

The first test suite needs `xdotool` and Pillow with XCB support. It starts a
**second, independently authenticated Xvfb** for the GTK window. It never
uses the user's display for automated typing or screen capture. It drives
real keys through the window, checks fresh true-color shell responses and
Foot SGR mouse press/release and wheel input, and checks Niri's 900×1105
tile, the maximized 1800×1105 tile and a corresponding doubling of PTY
columns. It selects the shell and Help using their centered tabs and checks
keyboard input in both. It opens Form Browser with Alt+W, checks the start
page, follows the guide link with Tab and Enter and verifies Back using
guest pixels. It switches workspaces and checks a Form example in another
terminal. Lynx must open the local start page, follow a relative
link between two newly created
pages and return to the first page with **Left**. Only this synthetic
test records a private guest PTY to verify the navigation sequence.
The viewer does not start a recording when launched normally. It commits a copy
of `double.form`, inserts a random color comment in Nano, checks the modified
status, renders the color from `git diff`, checks both affine proofs and commits
the edit. A cold GUI boot must find both commits on `main`, the guest identity
and a clean tree, check the working file, render the color from the committed
blob without retyping it and return the typed exit status. Another Foot
fetches the working file over guest loopback, compares the exact blob ID
with HEAD and checks the downloaded proof. Stopping the server must cause
connection refusal. The guest also saves a random checkpoint, changes the
file again and deliberately exceeds 64 MiB.
The failed save must leave an incomplete stage, not a success message.
After exit 23 a third guest must read the last acknowledged value and the
monitor must clean up the stage. A separate headless test serves a saved
edit, refuses a different file, then serves a failing draft after a rename.
Only the saved edit may be served after a cold restart. Rejection cases
include a local Git transport attempt (`git ls-remote .`), unsafe volume
paths, malformed and short input, invalid strip bounds and excess decompressed
output. The session suite retains native/KVM screenshot parity and its negative
controls. Offscreen GL readback used the host Intel Arc B390. The private
GTK checks cover software GL and Cairo fallback. The joined grant test
uses the actual host shortcut, guest receiver, Foot and guest playback
probe with a fixed binary response and an in-memory sink. TLS is tested
separately on loopback. These tests use neither public sites nor speakers.

The Jcode tests use a new temporary home per boot and no network grant.
The four launcher, navigation and tool boots have no volume. They calibrate
text recognition with normal and bold glyphs in the original Foot.
Two separate boots check the shortcut and one Waybar click. The ordinary
Jcode welcome screen must show its question and both choices in the
right-hand tile, with an active tab beyond the original Foot underline.
**Alt+Q** must remove that highlight and return to the original terminal.
A third boot decodes the simulator's welcome, three-provider summary and
selection cards from guest pixels. Nine screen checks require both directions
of travel and both arrow reversals. A fourth boot drives the offline tool
call above. After independent screen clears, the exported text must show
the randomized prompt and reply, and the player must show the same prompt
and tool intent, then quit with status zero on **Q**.
No test accepts a login or imports provider credentials.
Two more boots share a fresh test volume. The first
exports a randomized note and runs `save`. The second must show the empty
home counter, reimport the export and display the exact note on a keyword
search. Its input never contains the random text. Closing the input pipe
must shut down each desktop cleanly. The PTY test separately
checks edge-triggered readiness on Linux, Form KVM and Form TCG. These are
observations about this setup, not machine-checked isolation or timing proofs.
