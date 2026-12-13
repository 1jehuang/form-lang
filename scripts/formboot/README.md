# Two-job Form x86-64 boot gate

From the checkout root, with the project toolchain, Bash, GNU binutils and
coreutils, cmp, awk, grep, sed and `qemu-system-x86_64` (TCG, long mode, NX):

```sh
export PATH="$HOME/.elan/bin:$PATH"
scripts/formboot/test.sh
```

For integration without mutation tests, use the original one-object entry:

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build FormLang.Sys.KCarveX64
d=$(mktemp -d)
lake env lean --run scripts/formrace/emit.lean "$d/form_carve.o"
scripts/form-boot-x64.sh "$d/form_carve.o"
```

The runner now also needs the built Form modules and Lake to emit the
supervisor dispatcher. It links two native Form objects into one Multiboot
image per fixture, resolves relocations before ELF32 container conversion,
and boots without a guest OS. No runtime loader or host execution of either
object. The supplied ELF64 object and build tools are trusted: use the
checkout's emitter, not untrusted ELF input.

`Architecture.BootCarve` chooses when `form_carve` reads the region cursor.
Both candidates satisfy the original success, failure and register preservation
contracts for separated argument slots. They tie on fitting requests. Guarding
the load reduces a miss from seven Form ISA instructions and two loads to six
instructions and one load, with all other counts equal. This is a comparison
of two placements, not an x86 timing claim. The gate audits the selection and
compiled contract, then checks the linked winner against the original bytes.

## ABI v1

* Initial CPL3: RIP `user_entry` in shared RX page `0x200000`, RSP
  `0x205000` (exclusive top), R12 = private RW/NX data VA, other GPRs
  zero. CS/SS = `0x23/0x1b`, RFLAGS = `0x202` (IF, IOPL 0). Data VA A `0x201000`, B
  `0x202000`. Each peer VA is absent. The stack at `0x204000` has its
  own physical frame per job and unmapped neighbors. Separate four-level
  roots share a supervisor-only RWX identity mapping of the first 2 MiB,
  including kernel, tables, both jobs' backing frames and kernel stacks.
* `fixture.inc` adapts the user entry to SysV `form_carve` and issues
  traps. RDI, RSI, RDX, RCX, R8 = cursor index, remaining index, request
  bytes, output index, flag index. Indices are aligned virtual addresses
  divided by eight, gp zero. Data words 0..3 are cursor, remaining, output,
  flag. Words 4..6 supply the three requests. Arena starts at data + 128.
  Cursor/output values are byte addresses. A requests 24/41/40 from 64,
  B requests 16/81/80 from 96. Only Form decides fit and updates the four
  words. No arena contents are accessed.
* `int $0x80` yields, `int $0x81` exits. No arguments or return value.
  Yield and non-final timer ticks may resume only with normal user selectors,
  RIP within text and RSP within stack bounds (including exclusive top).
  GPRs and hardware IRET frame survive resumption, data segment selectors reset to null. User
  faults retire the job without retry, instruction skipping or dereferencing
  saved user pointers. Kernel exceptions, NMI, double fault and machine
  check are fatal, not job events. No IST or nested failure recovery.
* Each 16 KiB supervisor record starts with five u64s: runnable token
  (record byte address or zero), CR3, peer record address, supervisor
  data alias, data VA. A sixth u64 at +40 holds remaining timer deliveries.
  The rest is a downward kernel stack. TSS.RSP0 is
  record + 16384. From RSP0 - 176 upwards: R15..R8 descending, RBP, RDI,
  RSI, RDX, RCX, RBX, RAX, vector, error (synthetic zero if absent), RIP,
  CS, RFLAGS, RSP, SS. Entry checks saved CS, frame location and CR3.
* Ring 0 calls SysV `form_dispatch(currentSlot/8, peerSlot/8, token,
  resultSlot/8)` using three distinct kernel words. Token is current
  record for a valid yield or resumable tick, zero otherwise. Form stores it, chooses the
  runnable peer first, otherwise the token, and writes the result. Zero
  means stop. Assembly reloads CR3 and TSS.RSP0 and restores via IRETQ.
  `BootDispatch` selects a certified implementation. `X64Dispatch` and
  `KCarveX64` pin the emitted bodies and decoder boundaries. Both linked
  ELF containers are checked before launch. `X64DispatchLow` proves the
  dispatcher body under explicit identity-translation hits. These are not
  proofs of the assembly, linker, processor, QEMU or end-to-end isolation.

## Timer retirement

Every image programs PC PIT channel 0 (mode 2, divisor 59659, about 20 Hz)
and remaps the 8259 pair to 32/40 with only IRQ0 unmasked. Vector 32 is
a DPL0 interrupt gate with synthetic error zero. IF is clear in the kernel.
The handler acknowledges the master PIC even on exhaustion. Each delivery
charges the interrupted job one of three ticks, never refilled on yield.
The third passes zero to the unchanged dispatcher. IRQs bypass synchronous
trace and invocation reset. Exhaustion is not a successful invocation and
produces no response or scrub. These slots are not reused.

`test.sh` runs a separate spinner boot. To run it alone after the build above:

```sh
cp "$d/form_carve.o" "$d/payload.o"
lake env lean --run scripts/formboot/Dispatch.lean "$d/dispatch.o"
bash scripts/formboot/qemu.sh "$d" spinner
```

A loops on `inc` and `jmp` without a trap. Test-only instrumentation checks
the PIC in-service bit, interrupted loop RIP and increasing saved R13 before
each EOI. The exact transcript requires A ticks alternating with B's fit,
rejection and exact-fit exit, then DONE and status 33. Removing EOI must
stall after exactly one tick and one yield (5-second watchdog, status 124).
Allowing four ticks must finish with status 33 but fail transcript comparison.

The bound is in delivered IRQs, not instructions or wall time. Assume a
single QEMU PC CPU with working legacy IRQ routing, interruptible user code,
finite kernel paths and a responsive UART. Pending ticks can coalesce or
arrive just after a switch. `qemu.sh` uses TCG `-icount shift=5,sleep=off`
to stabilize virtual time so short peer slices finish between interrupts.
No general fairness or real-time guarantee follows.

## Evidence and limits

`qemu.sh` checks the entire COM1 transcript against independent vectors
and requires debug-exit status 33. Each trap reports job VA, vector, error,
CR2 for #PF (else zero), user RSP and four state words as hex. `FORM BOOT
DONE` means no runnable jobs, not correctness. Only the runner prints
`FORM BOOT PASS` after all 12 boots. A reset, 15-second timeout, missing,
extra or out-of-order event fails. Normal order is A B A B A B. Fault
boots check supervisor and peer protection (including the supervisor alias
of live B data), text write, NX fetch, I/O, invalid opcode with null stack,
guard and malformed yield. The survivor must complete. `test.sh` also
requires cleanly terminating but incorrect images to be rejected: exposed
peer PTE, shared stack and clobbered saved R12. Byte mutants of both
functions and the no-op allocator are rejected before boot.

This is a static, single-CPU integer-only experiment. No
other device IRQ service, FP/SIMD
context, process creation, reuse/scrubbing, IPC, general syscall interface,
precise CPU accounting, side-channel defense or hardware validation. The
serial oracle intentionally exposes fixture state to the host. Fixed cases
exercise architectural permissions, not arbitrary hostile workloads.
