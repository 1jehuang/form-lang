# Boot a Form Kernel Arch session in a window

Use this to try the **UEFI handoff**, parallel user threads, Bash, Nano,
Git and two graphical environments. Both run inside a disposable guest.
For a different, Linux-hosted Form desktop with Waybar and an optional
persistent workspace see [the Niri launcher](NIRI-DESKTOP.md).

**No installation or physical boot.** Do not copy an image to an ESP,
change boot settings or replace a working kernel. The guest does not mount
or import your installed Arch system. Its files, including commits, are
lost when it stops. Use only public sample data.

## Start the guest

From a full trusted checkout on the prepared x86-64 Arch host, as your
ordinary user in a graphical session:

```sh
sha256sum -c bootstrap/form.sha256
python3 -B scripts/xps/arch_console.py --run
```

1. Wait for a fresh checked build. This can take tens of minutes. The
   [launcher](../scripts/xps/arch_console.py) uses private executable scratch
   space (`JCODE_SCRATCH_DIR` if set). It does not take an existing kernel,
   EFI, archive, disk or volume path.
2. Click **Start guest**. Wait for **Form Arch RAM. No save.** Press **R**
   then **Enter** to boot, or **T** to test and return without booting.
   After **T**, dismiss the result with a key. Even **R** or **Enter** at
   this point only returns to firmware. Restart for a new attempt.
   **Esc** cancels. A key already waiting at the initial
   check, an unexpected key or a timeout does not grant consent. If firmware
   declines the boot, restart the guest or close the window.
3. At `form> ` try the commands below. Use a US keyboard. `desk` opens a single
   Wayland terminal with a `foot> ` prompt. Type `exit` there to return to text.
   For a window manager, run `niri-desk` from the text prompt. **F12** closes
   the graphical session and restores the console. Type `exit` at the text
   prompt to end the shell.
4. Close the viewer to discard the guest. **Restart…** asks before discarding
   it. Cancel keeps the session. Confirming starts a new VM with new firmware
   state and media from the already checked in-memory image. Click **Start
   guest** and confirm again. Restart does not rebuild the supervisor.

```sh
form --check --kind rows /demo.form
form --kind rows /demo.form binary
wc -c binary
cp /demo.form demo.form
git init
git add demo.form
git commit -m baseline
desk
```

In Foot, try `nano demo.form`. Add a comment beginning with `# ` above the
first line. **Ctrl+O**, **Enter** writes the file, **Ctrl+X** leaves Nano.
Check `git diff`, `form --check --kind rows demo.form`, then `exit`. The changes are
visible on the text console too. `git init` selects `main`. Commits use
`Form Offline <offline@localhost>`, not your identity. Git transports are
disabled by default. There are no host credentials, hooks or remote helpers.

## Working in Niri

Run `niri-desk` and wait for `niri> `. Start from a new guest to try this:

1. In Foot, run `cp /demo.form edit.form` and `nano edit.form`. Add a comment,
   then **Ctrl+O** and **Enter** to write the buffer to the guest's RAM.
2. **Alt+Enter** opens a second Foot shell in `/tmp`. Run
   `form --check --kind rows edit.form` there. **Alt+Left** and **Alt+Right** move focus.
   **Alt+R** cycles widths, **Alt+F** maximizes a column, **Alt+Space** shows
   the overview and **Alt+Q** closes a window. Host shortcuts can take priority.
3. Finish writing any files before **F12**. It ends the desktop, not the VM.
   At `form> ` run `cat edit.form`. Save here means visible to other guest
   applications until reset, not durable. A new boot starts empty.

Niri runs in the guest on a private 1280×800 Xvfb display with software
rendering, no TCP listener and no host X authority. The
[bridge](../scripts/xps/niri_fb.c) fits that display into the current FormFB
mode, centers it, transfers changed spans and translates evdev key events.
It restores the saved pixels and terminal settings on normal F12 exit.
A hung server, I/O failure or forced termination can still require a VM
restart. This profile has no pointer, GPU acceleration, system tray or
external network.

## Preview a project over guest loopback

In the first Niri terminal run `cp /demo.form edit.form`, then
`preview edit.form`. Open another with **Alt+Enter** and run:

```sh
curl -fsS http://127.0.0.1:8080/edit.form >copy.form
diff edit.form copy.form
form --check --kind rows copy.form
```

Try editing `edit.form` with Nano in the second terminal and fetching it
again. The [preview](../scripts/xps/local_web.py) serves only the selected
regular file in the current directory, up to 64 KiB. Use a short simple
name ending in `.txt` or `.form`. The default is `note.txt`. **Ctrl+C** in
the first terminal stops it. No service starts automatically. Anyone in
the same guest can read the published file. Use only public sample data.
This exercises Form sockets between guest processes, not an Internet
connection. There is no host port, network device or route off the VM.

## What this uses

* KVM access, QEMU x86-64, OVMF at `/usr/share/edk2/x64/OVMF.4m.fd`,
  mtools, Python 3, Bash, GNU binutils, Clang, `lld-link` and `zstd`.
  Interactive mode needs GTK 3, PyGObject and Cairo. There is no automatic
  switch to another accelerator or a host terminal.
* Public Arch binaries and libraries verified for ownership and location,
  including `script`, Bash, coreutils, Nano, Git, diff, find, less and Foot.
  Packaging also uses `pacman`, `readelf`, Wayland server headers,
  `wayland-scanner`, `wayland-protocols`, libxkbcommon, `xkbcli`, XKB data,
  Liberation Mono, the C.UTF-8 locale and Linux and Foot terminfo.
  Niri also needs Xvfb, xkbcomp, X11, XTest, XDamage, Mesa, ICU 78 and
  their package-owned dependencies. The local preview uses Tcl 8.6, curl
  and coreutils. GCC builds the static thread fixture.
  The launcher neither installs packages nor downloads them.
* A 16-vCPU Q35 guest with 2,560 MiB, emulated VGA and 8042 keyboard, no
  NIC, no device pass-through, no host share and one read-only synthetic
  FAT medium. The GTK viewer uses a private QEMU monitor for input and
  screen capture. The guest sees neither a host display socket nor a clipboard.

The interactive layout populates just the measured APIC IDs 0, 8, 16, 24,
32, 34, 36, 38, 40, 42, 44, 46, 64, 66, 68 and 70. QEMU reserves 71
slots, **not** 71 running CPUs. It puts at most 1,632 MiB below 4 GiB to
exercise a tight placement. That number approximates a Linux RAM span,
not the amount available to UEFI on this laptop.

The earlier uncompressed image could not boot in this layout. The tested
122,890,240-byte PE contains a 340,536,832-byte expanded archive. Each
32 MiB slice (the last may be shorter) is a separate Zstd frame. The
loader checks the packed digest before decoding, clears scratch between
frames, requires exact input and output lengths and checks the plain
digest before offering the prompt. The 1 GiB arena still has to fit.

**T** tests a low startup-page allocation, the embedded memory map and
board preparation, and checks that the page was freed. PASS does not
start other processors or call `ExitBootServices`. Both results return
as `EFI_ABORTED`. The outer loader requests release of its two larger
allocations but does not verify those two return codes. A failure before
the prompt, such as an unavailable arena, cannot show a test result.

The guest starts a test shell, not a multi-user login. For `desk`, the [small Wayland
server](../scripts/xps/fb_foot.c) uses the guest framebuffer and evdev
keyboard. It displays one client, not Niri. It does not provide accelerated
rendering, a touchpad, a general window manager or a graphical web browser.
The [standalone native console](XPS-NATIVE.md) has a separate PS/2 pointer
path and no Linux ABI.

`desk` fills the **guest's current FormFB mode**. It does not change the
firmware mode, read the host display or enlarge the 80x25 text console.
Foot draws at native resolution. The font stays at 16 pixels on 640x480
and 1280x800 and grows to 26 pixels on 2880x1800. This is a mode-based
estimate, not a physical DPI measurement. At the XPS layout of 32 bits per
pixel and a 12,288-byte pitch, only 11,520 bytes per row are visible. The
server skips the remaining 768 bytes on reads, updates and restoration.

The untrusted server saves the original visible words before drawing. It
stores each row's repeated trailing color once, including any reserved bits.
Foot still needs a full-size shared buffer. Repeated launches or other RAM
files can exhaust the guest's finite allocation budget. A failed launch is
an error, not a smaller desktop. Restarting discards all guest files.

## How processors join

The embedded path rebuilds the [MADT roster](../scripts/kernel/EfiRoster.form)
from the checked firmware snapshot. It puts the boot processor (BSP) first,
keeps noncontiguous IDs, and rejects duplicate or inadmissible records and
more than 16 enabled processors. After boot services exit it sends targeted
[INIT/SIPI requests](../scripts/kernel/EfiLaunch.form), joins the processors
and checks disjoint MiB stripes of the 1 GiB arena beyond the archive. A sent
IPI alone is insufficient. Each secondary (AP) must also acknowledge a real
timer interrupt on its private park root before the BSP can enter the OS.
There is no fallback that hides a missing AP. A post-exit failure can halt.

The BSP alone schedules and runs kernel services. Under the
[Twin protocol](../scripts/kernel/Twin.form), APs can execute different
user threads in parallel with it. The pinned [adapter](../scripts/kernel/EfiEntry.form)
projects a user root into a private shadow, captures calls, traps and timer
slices and switches back to a high-only park root before reporting completion.
The BSP joins outstanding work before servicing it. A deferred page fault
retries the original instruction on the BSP, not a stale page-table result.
See [the service boundary](RESIDENT.md#linux-applications).

This depends on stable, truthful firmware tables, coherent write-back RAM,
exclusive interrupt routing, ordinary four-level paging, default-base xAPIC
or already enabled x2APIC with matching IDs below 255, and a monotone TSC
at most 10 GHz over the waits. No competing DMA, aliasing writer or firmware
state change is allowed. The raw x86 transitions and register behavior are
explicit assumptions, not a proof of hardware, interrupt timing, fairness
or safe takeover of an installed machine.

## Checks and limits

Without `--run`, the launcher builds the same image and runs the
[automated KVM/OVMF checks](../scripts/xps/test_arch_console.py). No host
graphical session is needed. The result is JSON on stdout, progress on stderr.

To check pitched rows separately, run
`python3 -B -m unittest scripts.xps.test_fb_geometry scripts.xps.test_niri_geometry`. This compiles the same
geometry, damage and restore code against synthetic memory and mocked I/O.
It tests both pixel orders, independent client and panel strides, padding,
short transfers and failures. A QEMU screen dump cannot show pitch padding.

* **Checked by Form and the publisher:** the ordinary supervisor build,
  [console adapter byte binding](XPS-CONSOLE-IO.md), reviewed 72-module EFI
  profile, implementation flows, work and 8,240 linked propositions. The
  packager compares the complete 126,212-byte RX section with the ELF twin
  and checks the PE layout. The four silent substitutions and two CPU
  providers are checked separately, not passed off as the original ELF.
* **At boot:** [carrier selection](../scripts/kernel/EfiStation.form) checks
  the embedded extent, loaded-image bounds, silent adapter bytes, supervisor
  digest, packed and plain `newc` digests and archive magic. This path does not probe disks
  or accept an external root. Only a successful [two-key confirmation](../scripts/kernel/EfiConsent.form)
  permits the attempt to leave firmware. Board and allocation checks still
  apply. A failed exit can leave the machine halted, not back in firmware.
  Digests bind the fixture, not its publisher. This is not Secure Boot.
* **Guest acceptance:** the test requires a fresh Nano edit, Git history
  and compiler output, the single-client Foot corners, a Niri resize and
  a second shell checking a file from the first, including a loopback HTTP
  fetch, a missing resource and a stopped listener. Focus must follow the
  keyboard and the first window's truecolor marker must return. It also
  checks terminal and pixel restoration, silent output and unchanged block
  counters after confirmation. Eight sessions, three returning preflights
  (XPS layout, 17 CPUs, missing 8042) and 18 refusals cover cancellation,
  missing 8042, over-capacity, wrong carrier, replaced CPU provider,
  invalid frame lengths, trailing frames and corrupt data even with a
  recomputed envelope digest. A hang is not a passing refusal.
* **Parallel execution:** on 1, 2, sparse 6, ordinary 16 and XPS-layout 16 vCPUs the
  [20-thread fixture](../scripts/xps/ap_threads.c) checks APIC IDs, sums,
  TLS, floating point, signals, timers, and 16 shared first-touch pages.
  Each task checks its FP accumulator and TLS after yielding between 48
  short bursts. Only a separate long run without voluntary yields contributes
  to the final sum and CPU mask. A wrong mask must report the actual mask
  and exit 1. [Sampling](../scripts/xps/ap_threads.py) speeds up at the first
  tagged job, with at most 256 stops and a ten-second observation budget.
  Stopped, read-only QMP snapshots must show each AP executing a distinct
  tagged user job at the same stop as a BSP user job on different stacks
  and roots. [The monitor](../scripts/xps/smp_boot.py) separately requires
  timer progress and new completed work on every AP. These pairwise
  snapshots do not claim all 16 ran simultaneously on physical cores.
* **Open:** [CPU measurements](XPS-UEFI.md) are not physical boot evidence.
  Firmware mappings, reservations, ACPI, interrupts, actual input and display,
  DMA ownership, storage, power and recovery remain unqualified. No test here
  licenses use of the [external-media boot path](XPS-LINUX.md) on hardware.
