# Boot a Form Kernel Arch session in a window

Use this to try the **UEFI handoff**, Bash, Nano, Git and a single Wayland
terminal. For a live Niri desktop with an optional persistent workspace, use
[the Niri launcher](NIRI-DESKTOP.md) instead. Both run in guests.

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
   then **Enter**. **Esc** cancels. A key already waiting at the initial
   check, an unexpected key or a timeout does not grant consent. If firmware
   declines the boot, restart the guest or close the window.
3. At `form> `, try the commands below. Input uses a US keyboard. `desk`
   starts a real Foot client. The prompt there is `foot> `. `exit` in Foot
   returns to the text console. `exit` in that console ends the shell.
4. Close the viewer to discard the guest. **Restart…** asks before discarding
   it. Cancel keeps the session. Confirming starts a new VM with new firmware
   state and media from the already checked in-memory image. Click **Start
   guest** and confirm again. Restart does not rebuild the supervisor.

```sh
form --check /demo.form
form --kind form /demo.form binary
wc -c binary
cp /demo.form demo.form
git init
git add demo.form
git commit -m baseline
desk
```

In Foot, try `nano demo.form`. Add a comment beginning with `# ` above the
first line. **Ctrl+O**, **Enter** writes the file, **Ctrl+X** leaves Nano.
Check `git diff`, `form --check demo.form`, then `exit`. The changes are
visible on the text console too. `git init` selects `main`. Commits use
`Form Offline <offline@localhost>`, not your identity. Git transports are
disabled by default. There are no host credentials, hooks or remote helpers.

## What this uses

* KVM access, QEMU x86-64, OVMF at `/usr/share/edk2/x64/OVMF.4m.fd`,
  mtools, Python 3, Bash, GNU binutils, Clang and `lld-link`.
  Interactive mode needs GTK 3, PyGObject and Cairo. There is no automatic
  switch to another accelerator or a host terminal.
* Public Arch binaries and libraries verified for ownership and location,
  including `script`, Bash, coreutils, Nano, Git, diff, find, less and Foot.
  Packaging also uses `pacman`, `readelf`, Wayland server headers,
  `wayland-scanner`, `wayland-protocols`, libxkbcommon, `xkbcli`, XKB data,
  Liberation Mono, the C.UTF-8 locale and Linux and Foot terminfo.
  The launcher neither installs packages nor downloads them.
* A one-vCPU Q35 guest with 512 MiB, emulated VGA and 8042 keyboard, no
  NIC, no device pass-through, no host share and one read-only synthetic
  FAT medium. The GTK viewer uses a private QEMU monitor for input and
  screen capture. The guest sees neither a host display socket nor a clipboard.

The guest starts a test shell, not a multi-user login. The [small Wayland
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

## Checks and limits

Without `--run`, the launcher builds the same image and runs the
[automated KVM/OVMF checks](../scripts/xps/test_arch_console.py). No host
graphical session is needed. The result is JSON on stdout, progress on stderr.

To check pitched rows separately, run
`python3 -B -m unittest scripts.xps.test_fb_geometry`. This compiles the same
geometry, damage and restore code against synthetic memory and mocked I/O.
It tests both pixel orders, independent client and panel strides, padding,
short transfers and failures. A QEMU screen dump cannot show pitch padding.

* **Checked by Form and the publisher:** the ordinary supervisor build,
  [console adapter byte binding](XPS-CONSOLE-IO.md), reviewed 65-module EFI
  profile, implementation flows, work and 7,450 linked propositions. The
  packager compares the complete 111,057-byte RX section with the ELF twin
  and checks the PE layout. The four silent substitutions are checked
  separately, not covered by claiming that the original ELF was unchanged.
* **At boot:** [carrier selection](../scripts/kernel/EfiStation.form) checks
  the embedded extent, loaded-image bounds, silent adapter bytes, supervisor
  and plain `newc` digests and archive magic. This path does not probe disks
  or accept an external root. Only a successful [two-key confirmation](../scripts/kernel/EfiConsent.form)
  permits the attempt to leave firmware. Board and allocation checks still
  apply. A failed exit can leave the machine halted, not back in firmware.
  Digests bind the fixture, not its publisher. This is not Secure Boot.
* **Observed in guests:** the test checks framebuffer pixels for the compiler,
  Git history and a fresh Nano edit, all four Foot corners, a lower-right
  truecolor response, file readback, restored terminal state and surrounding
  pixels, silent output and unchanged block counters after
  the prompt. It requires ten distinct refusal cases, including cancellation,
  missing 8042, an attempted external transport without the TCG identity and
  corrupted embedded fields. A hang is not a passing refusal.
* **Open:** [CPU measurements](XPS-UEFI.md) are not physical boot evidence.
  Firmware mappings, reservations, ACPI, interrupts, actual input and display,
  DMA ownership, storage, power and recovery remain unqualified. No test here
  licenses use of the [external-media boot path](XPS-LINUX.md) on hardware.
