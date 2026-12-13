# COM1 TX fixture

Run `lake build FormLang.Sys.KSerial` and `scripts/kserial/test.sh` from the
repository root. The latter builds the module, runs Lean regressions and emits
the driver, then uses GNU as/ld, Python 3 and QEMU x86-64 TCG. Only guest code
performs port I/O. No network, disk image, KVM, serial passthrough or kernel
integration. Multiboot enters the standalone ELF32 harness, which enables long
mode and calls the emitted 88-byte function. RDI = zero-extended byte, RSI =
64-bit unsigned poll budget. RAX = 1 queued or 0 timeout. Clobbers RCX, RDX,
RSI, R8 and flags. Requires normal call/return stack and port permissions.

* `checked` and `replay_exists`: ordinary Sys `Eval` and compiled ISA `Steps`
  with exact read/write counts on a replay of each device trace. Positive
  slots supply THRE samples in descending order. Slot zero receives the byte.
* `ports`: interpreting the compiled load and store sites as volatile port
  operations instead gives exactly the `X86PortMmio.putc` interaction tree.
  `transmit` uses its 16550 relation. Assume initialized, exclusive COM1 with
  DLAB clear and THRE stable from ready observation to write. No eventual
  readiness, physical delivery, UART initialization or line timing proof.
* `Target.decoded` checks the concrete lowering and displacements by decoding
  the emitted stream. `X64.enc`/`dec` cover ordinary instructions. The local
  IN, AND and OUT opcode readings, x86 execution correspondence of the
  specialized selection, and the boot harness are **not** an x86 execution
  refinement proof. `Target.mask` checks the bit projection.
* Guest success requires a zero-budget timeout then exact binary serial output
  00 through ff. A second boot forces the mask immediate to zero in a temporary
  copy, exercising finite busy timeout with no output. This is fault injection,
  not a claim that QEMU itself held THRE low. Debug exit 33 and 35 distinguish
  successful transmission and the expected negative control from a hang.
