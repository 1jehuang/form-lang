# Standalone COM1 RX

From the repository root, run `scripts/krx/test.sh`. Requires the existing
`lake build FormLang.Sys.KSerial` dependency artifacts, GNU as/ld, Python 3
and QEMU x86-64. The test recompiles RX locally under this directory, emits
RX and TX, and boots an independent Multiboot ELF32 under TCG. The long-mode
bootstrap follows `scripts/kserial/fixture.S`. Guest serial data uses only
anonymous pipes, with no monitor, network, disk, KVM or host UART.

## Contract

`rx` takes an unsigned poll budget in Sys register 1 (RSI). Register 16 (R8)
returns 0 timeout, 1 byte, or 2 line error. Only 1 makes register 20 (RAX)
valid. RCX, RDX, RSI and flags are scratch. Requires exclusive initialized
16550 COM1 with DLAB clear, port access, a call stack and a stable ready
byte through the RBR read. LSR bits 1–4 or 7 abort even with DR set. No
retry or drain on error. A zero budget performs no port reads.

The fixture sends `a5` after initialization. Send one little-endian u16
length followed by that many raw bytes. Lengths above 256 return 3 before
reading any payload. Reply: u8 status, u16le payload bytes received, then
**only on success** the exact payload. Empty is valid. Extra input is not
part of the frame. Timeout during either header byte reports count zero.
At most 258 calls with 1,000,000 polls each, plus the zero-budget check.
These are iteration limits, not deadlines. TX uses 65,536 polls per byte.
Debug exit 33 means the report completed, not necessarily RX success.

## Evidence and limits

* `checked` proves Sys Eval and ISA Steps on replay memory, including load
  bounds, no stores and result correspondence. Positive descending slots
  contain masked LSR samples, zero contains RBR.
* `ports` proves the volatile compiled interpreter equals `poll` for every
  initial state. `bounded` bounds device events and successful byte values
  for arbitrary device relations satisfying the access width contract.
* `Target.decoded` checks the emitted 114 bytes and branch offsets with
  X64.dec and local IN, AND and MOVZX recognition. Specialized x86 execution,
  UART behavior and assembly framing are tested, not proved refinements.
* Lean checks all LSR bytes and data bytes. QEMU checks binary equality,
  truncation with stdin still open, size limits, and an injected error in a
  temporary RX image. The latter substitutes OR for AND to force a nonzero
  error bit, not an actual UART fault. No pinned image integration.
