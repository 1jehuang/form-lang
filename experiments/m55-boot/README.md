# Form Kernel: a returning Cortex-M55 startup test

**Simulation only.** The 180-byte image exercises real Form Kernel code, not
the x86-64 [resident supervisor](../../docs/RESIDENT.md) or a glasses firmware
image. It starts at a virtual reset vector, clears a small workspace, chooses
a task token and returns to the caller. No Frame source, vendor firmware,
phone, device connection, installation or persistent writes are involved.

## Run from the repository root

Use a trusted Form checkout, Python 3.11+, LLVM's `llvm-mc` with the Thumb
backend and `llvm-objcopy`, and `qemu-system-arm` with `mps3-an547`. The last
command also needs `renode`. If the emulators are not on PATH, set `QEMU` and
`RENODE` to their executable paths. Each command builds in a fresh temporary
directory. The driver does not export a binary.

```sh
python3 -B experiments/m55-boot/run.py
python3 -B experiments/m55-boot/test_boot.py -v
python3 -B experiments/m55-boot/test_crosscheck.py -v
python3 -B experiments/m55-boot/crosscheck.py
```

## What is checked

1. [image.py](image.py) loads the compiler matching the checkout's digest and
   compiles [KernelReset](../../FormLang/KernelReset.form) and
   [KernelDispatch](../../FormLang/KernelDispatch.form) with the normal
   `--kind form` proof checks. The first clears a caller-owned range, **not**
   the CPU or firmware. The second saves a resume token and selects a ready
   peer or the local token. A peer here is a task slot, not another arm.
2. [Start.form.in](Start.form.in) embeds the emitted rows with Form's inline
   statement. The `start_raw_image` theorem compares the resulting 24 rows
   to the original modules' independent raw folds plus the startup code.
   Rows 2–10 are reset and 17–22 are dispatch. No second copy of the leaf
   implementations is maintained.
3. LLVM assembles one four-byte Thumb slot per row with [a test caller](entry.s).
   The build quotes the assembled bytes into a new Form root. Form checks
   `linked_m55`: all 180 bytes, including vectors and return, equal the
   [reference encoding](Thumb.form) of that root's actual `@image`. Both
   compilations must emit identical rows.
4. `executed_m55` proves the contract below by interpreting the **same byte
   quote** in [Execute.form](Execute.form). `certified_m55` transports that
   result through `linked_m55` to `mBoard @image`. All three are required
   before the builder returns the image. The execution checks are not just
   another encoding comparison: [test_boot.py](test_boot.py) changes both
   the reference and the machine bytes to loop instead of returning. The
   link still passes but execution fails. Even an extra peer read or a
   repeated identical resume-token store with the right result, instruction
   count and return fails the access contract.
5. [run.py](run.py) checks the paused QEMU guest's image, stack and inputs
   before starting it. The guest must clear stale words, select the expected
   token, preserve both guards and return to the caller's wait instruction.
   The host enforces the deadline. A guest that writes a valid answer but
   never returns fails. [test_boot.py](test_boot.py) also changes code,
   proofs, reset vectors, branch bytes, return bytes and observations.
6. [crosscheck.py](crosscheck.py) sends identical bytes and inputs through
   QEMU and a [minimal Renode core](core.repl). After two caller instructions,
   Renode steps from `0x50` until the first return to `0x48`, with a hard
   stop after 65 body instructions. It takes r0–r11 from the first frame,
   then predicts every register transition through return. Each frame must
   also match the expected r12, SP, LR, PC, instruction count, all 180 code
   bytes and eight data words. This includes the last loop test at `0x68`
   and the clear at `0x7c`, before dispatch can mask an error. The checker
   verifies the address and value registers for each store and the address
   and loaded value for each read. These are **observed operands and effects**,
   not status flags, bus events or hardware cycle counts. A separate WFI
   step must reach `0x4a`. [Trace tests](test_crosscheck.py) reject missing
   frames, bad operands and transient changes such as a nonzero r6 at the
   final zero test, even when the final RAM is correct.

## Proved in Form for the 100-byte body

Start at `0x50` with arbitrary scratch registers, input tokens and old
memory. The partial decoder consumes the assembled little-endian halfwords
in four-byte slots. It distinguishes wide instructions, CMP/BEQ, operations
followed by NOP, and branches that skip their padding. It rejects unknown
forms and out-of-range data accesses. Slots are **not** instruction counts.

* `TContract` fixes the full ordered data trace. Store zero to words 2, 3,
  4 and 5, in order. At `0x7c` (27 slots, 46 instructions) the four words
  are clear and there have been no data reads. Read word 0. Only for a
  nonzero request, save it to 2, read 1 and store the selected token to 3.
* `TFirst` rules out an earlier return or fault at any shorter slot prefix.
  The first `BX LR` completes after 34/39/40 slots or **58/64/65 body
  instructions** for empty/local/peer, including `BX` but not the caller.
* `TFrame` preserves every other word of the input memory, not just the
  guards. The trace also records stores that do not change the value.

## Assumptions and observations

The test assumes readable instructions in virtual ITCM at zero and exclusive
access to eight aligned 32-bit words in virtual DTCM. Registers r0–r7 are
scratch in this private calling convention. r12 is the buffer base and LR
is a valid Thumb return link. Assume normal execution without exceptions,
IT state, address aliasing or interference. Inputs are 32-bit tokens.
Only indices and a positive countdown are used for
arithmetic, and each token is copied or tested for zero. No arbitrary Form
word, address or subtraction can be lowered by this experiment. This is not
a general backend or a proof of the Arm architecture, vector handling, the
caller, interrupts or the physical memory map.

| Words | Before | After reset leaf | After return |
| --- | --- | --- | --- |
| 0, 1 | request, peer | unchanged | unchanged |
| 2, 3 | stale data | 0, 0 | request, selected token |
| 4, 5 | stale data | 0, 0 | 0, 0 |
| 6, 7 | guards | unchanged | unchanged |

A zero request selects nothing, even with a nonzero peer. Otherwise the
peer wins when nonzero. QEMU and Renode agreed on all three paths with
Form 0.5.0, QEMU 11.1.4 and Renode 1.17.1. The December 23, 2026 UTC replay
observed the three predicted body counts in Renode. The image SHA-256 was
`a4ad32b773a7246017297b75bce8589a65097ba69c5e30e7380a6a6231f7a881`.

**G2 decision: do not flash.** This test does not exercise the x86 Multiboot
entry or provide a G2 loader. Each virtual cold start loads RAM again.
Neither emulator establishes execution on a retail pair, survival of a
power cycle or independent restoration of the original firmware on either
arm. Evidence for native entry and recovery on the actual hardware and
firmware revision must come before any physical trial.
