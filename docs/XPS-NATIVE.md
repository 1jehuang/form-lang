# Form Native: x64 EFI handoff and RAM console

**Not an installer, a replacement for the Linux kernel, or a recovery tool.**
Use the isolated VM tests only. Do not put this on your ESP,
change boot entries or replace a working loader. Confirming the handoff
leaves firmware services. There is **no return to the boot manager** after
that point, even if the keyboard or screen stops working.

This image has its own Form kernel. It does not check for an emulator
name. It uses the firmware's current display mode and mappings, then
switches to its own stack, draws directly into the framebuffer and polls
for keyboard and optional PS/2 pointer events. It does **not** boot Arch.
The [Linux ABI supervisor](XPS-LINUX.md)
still requires a test VM. The [workbench](XPS-WORKBENCH.md) is the
other, returning EFI application.

## Build without installing

From a trusted checkout on the x86-64 Linux build host, in a writable
working directory without a pre-existing `FormNative.efi`:

```sh
sha256sum -c bootstrap/form.sha256
python3 -B scripts/xps/handoff.py
```

This builds and checks a file in the current directory. It does not launch
it. The builder verifies the whole PE before linking the finished file to
its final name; a collision fails instead of overwriting an existing file.
The tested image is 80,896 bytes, SHA-256
`9a7d7f65badb4f28b59ab73b00991374400a2d38f9267df4fc1ac465667cba9e`.
It is not a signed Secure Boot image.

## From preview to kernel

EFI reads the CPU roster and a bounded disk snapshot, starts the preboot
render workers, and offers a menu. **P** previews a 640 × 400 display.
**1**, **2**, **3** change pages. **Q**, **Esc** or a timeout cancels.
The preview uses optional firmware pointer protocols. In the tested
firmware neither USB nor PS/2 movement moved that cursor. The driver
described below starts **after** confirmation and ExitBootServices.

Only **N**, **D** or **A**, followed by **Enter** at a second prompt,
requests a handoff. Another character cancels. **N** uses the cached
snapshot. **D** asks the kernel to take over an NVMe controller. **A**
requests a diagnostic output stream on one specific emulated sound card.
The latter two modes are mutually exclusive and can reset a device and
enable DMA. **A device refusal does not undo the handoff.**

Before leaving, the loader checks a fresh memory map and its 2 MiB
private arena. A stale key permits one map refresh and one retry. After
the first exit attempt, an unrecoverable error halts rather than returning
to the menu. There are no more firmware calls on the kernel path.

* **1** shows system data. **2** browses the GPT slots with Left/Right.
  **3** edits a 48 × 10 RAM-only note. Use arrows, Backspace and Enter;
  **Q** types a letter in the editor. **Esc** returns to system data.
* **KEYS + MOUSE** means the PS/2 mouse replied. Move the white square,
  then press the left button to select a tab, **PREV** or **NEXT** on a
  checked GPT, or a position in the note. Clicking blank cells past the
  text moves to the end. The square turns peach while held. Dragging
  across a control does not trigger another click. Mouse input cannot
  confirm a handoff, type a key or halt the console.
* **Q** outside the editor halts the CPU. It does not power off. There
  is no save operation.
* With no ACPI 8042 advertisement the kernel paints a static notice and
  halts without reading or writing either port. **KEYBOARD POLLED** means
  the pointer was not admitted or lost framing. An advertisement does not
  guarantee input. Only a subset of translated PC/AT scan codes is handled.

### Post-exit pointer profile

The [8042 path](../scripts/xps/MousePort.form) requires the checked
FADT decision and exclusive, stable access to a compatible two-port
controller. It assumes a quiescent PS/2 command interface and that output
buffer status, including the AUX bit, describes the byte until read.
Initialization enables the second port (`A8`), routes each mouse command
with `D4`, sets defaults (`F6`), requests the device ID (`F2`) and only
enables reporting (`F4`) for standard ID `00`. Every device command needs
an error-free AUX `FA` reply. Each ready or reply wait is capped at 65,536
status samples, not a wall-clock guarantee. Up to 64 interleaved keyboard
events retain their status and replay in order. Refusal stops setup, not
the keyboard loop. It does not restore the previous mouse configuration.

The [decoder](../scripts/xps/MousePacket.form) accepts three-byte reports,
uses signed nine-bit deltas at one pixel per count, inverts Y and clips to
the 640 × 400 panel. It discards overflow reports and disables the pointer
on a transport error or a missing header marker. Silent byte loss cannot
always be detected. No wheel, extended packets, gestures, I²C HID or USB
input driver is implied. An XPS reporting a generic PS/2 mouse alongside
I²C HID is not evidence that its touchpad meets this protocol.

## What the direct paths do

[Preparation](../scripts/xps/BoardBind.form) uses firmware PCI I/O
information to select exactly one candidate, its bus address and BAR.
It checks a single segment-zero MCFG allocation starting at bus zero,
excludes known remapping tables and requires the arena below 4 GiB.
[After exit](../scripts/xps/BoardOwn.form), the kernel rereads PCI
configuration through ECAM, rechecks identity, BAR and policy, and uses
16-bit command writes with readback. Only the direct modes request
bus mastering. Memory remains reserved on errors. **This does not prove
that a failing device stopped DMA.**

**Disk.** The [NVMe driver](../scripts/xps/NvmOpen.form) enables the
controller with private queues, identifies the controller and namespace,
and creates one polled I/O pair. Its [only data command](../scripts/xps/NvmMedia.form)
is Read on NSID 1. It reads LBA 1, validates the primary GPT header, then
reads four 4 KiB pages for the 128 × 128-byte entry array and checks the
CRC. [Publication](../scripts/xps/NvmClose.form) requires successful
reads and closure: delete SQ then CQ, request normal shutdown, check the
status, then clear bus mastering. A failed direct attempt cannot display
the old EFI result as a successful native read. No filesystem or block
write interface is offered.

| Native disk stage | Meaning in the tested profiles |
|---|---|
| 4 / 6 | Header / array transfer failed |
| 5 / 7 | Header / array rejected |
| 8 | Validated primary GPT and clean close |
| 11 / 13 / 15 | Platform rejected / no unique candidate / unsupported endpoint |
| 20 | Closure not confirmed |

**Audio.** The [audio path](../scripts/xps/AudioDevice.form) targets
QEMU intel-hda (8086:2668, revision 1, subsystem 1af4:1100) with one
hda-output codec at address zero. It resets the controller, configures
command and response rings, sets a fixed route and plays a 48 kHz stereo
PCM test pattern. It watches stream position for twelve period crossings,
stops the stream, mutes, checks both ring stops and clears bus mastering.
Stage 30 reports that sequence, not audible sound. This is not an Intel
SOF driver or support for the laptop's speakers or microphone.

## Evidence and limits

[NativeBoot.form](../scripts/xps/NativeBoot.form) binds 62 modules,
186 ordinary procedures and 84 control-flow cuts. Form checks flows,
effects and 72 linked laws against the implementation. In particular,
under faithful read, comparison and write interpretations, the console
can reach controller initialization and polling only with an advertisement
of one. AUX dispatch can request only idle or repaint. The axis proof uses
unsigned comparison and saturating subtraction to bound the result. The
direct disk valid flag can be set only after stage 8 and successful close.
Changing an implementation and its flow plan together still breaks these
laws. Fifteen raw entries in a pinned 229-byte adapter cover ABI bridges,
stack transition, halt, port reads, five fixed port writes, fence and
clock. These instructions are trusted as catalogued, not proved correct
by their hash. The build checks 5,052
linked propositions, executable bytes, messages, relocation and final PE.
[Negative tests](../scripts/xps/test_handoff.py) change sources and
recompute closure hashes, and corrupt work, machine, ELF and PE evidence.
These are not proofs of general memory safety or arbitrary device behavior.

The [comparison](../scripts/xps/compare.py) runs 17 memory-only suites
on both Linux and Form. Separately the [boot harness](../scripts/xps/native_boot.py)
uses 26 isolated Q35/OVMF guests under TCG with the TCG CPUID label
withheld. The independent pixel oracle checks 412 full frames, including
editing, navigation, split RAM above 4 GiB and a missing 8042 controller.

* The QMP pointer walk compares 37 complete frames including selection,
  a held-button drag, an inactive tab gutter, both clipped corners and
  keyboard editing after a click. With the 8042 absent, a virtual USB
  click must not move the halted display. The [memory tests](../scripts/xps/MousePacket.inc)
  also interleave packets and key prefixes and exercise damaged reports.

* Five native reads total 16,896 or 20,480 bytes on 512- or 4,096-byte
  sectors. The tests also inject two read errors **after** EFI reads
  succeeded, and require zero reads for rejected topologies and DMAR.
* The synthetic disks are read-only and compared byte for byte. On corrupt
  primary GPTs the tested OVMF attempts one repair **before** confirmation,
  also observed without Form. The backend rejects it. The test permits no
  further attempts across handoff, no successful writes and no discards.
* A file-only WAV backend captures the diagnostic, not host audio. The
  [checker](../scripts/xps/native_pcm.py) requires 2,048 contiguous
  matching stereo frames under a constant gain and rounding model.
  Cancellation, wrong card and wrong codec must leave silent captures.

**Preconditions, not probe results:** trusted UEFI 2.11 x64 callbacks,
stable readable ACPI and PCI tables, preserved identity mappings and a
linear GOP framebuffer (8-bit RGB or BGR plus a reserved byte). Direct
I/O additionally needs exclusive quiescent hardware, stable bus routing,
correct MMIO attributes, coherent identity DMA without translation,
no hotplug, a monotonic constant-rate TSC and a reliable firmware stall.
Table absence alone cannot certify DMA safety. The disk profile requires
a conventional NVMe 1.4 controller, 4-byte doorbell spacing and a
metadata-free namespace. Audio timing assumes no unseen stream laps.
Delays and poll budgets are not physical cycle guarantees.

The firmware workers finish before exit. There is no post-exit SMP,
interrupt or page-table takeover, GPU acceleration, persistent root or
Linux userspace in this image. No XPS hardware is qualified by these tests.
