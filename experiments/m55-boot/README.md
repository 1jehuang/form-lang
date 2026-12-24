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
   compilations must emit identical rows. This proves byte correspondence,
   **not** a proof of Arm execution or a general Form backend. The checked
   reset behavior theorem is for Form's ISA.
4. [run.py](run.py) checks the paused QEMU guest's image, stack and inputs
   before starting it. The guest must clear stale words, select the expected
   token, preserve both guards and return to the caller's wait instruction.
   The host enforces the deadline. A guest that writes a valid answer but
   never returns fails. [test_boot.py](test_boot.py) also changes code,
   proofs, reset vectors, branch bytes, return bytes and observations.
5. [crosscheck.py](crosscheck.py) sends identical bytes and inputs through
   QEMU and a [minimal Renode core](core.repl). Renode stops at PC `0x7c`
   after 48 instructions, before dispatch can mask a missed clear. It then
   checks return to the caller (LR `0x49`, PC `0x4a`) after 13, 19 or 20
   more instructions. These counts describe the test, not hardware cycles.

## Scope of the result

The test assumes readable instructions in virtual ITCM at zero and exclusive
access to eight aligned 32-bit words in virtual DTCM. Registers r0–r7 are
scratch in this private calling convention. r12 is the buffer base. Inputs
are 32-bit tokens, only indices and a positive countdown are used for
arithmetic, and each token is copied or tested for zero. No arbitrary Form
word, address or subtraction can be lowered by this experiment.

| Words | Before | After reset leaf | After return |
| --- | --- | --- | --- |
| 0, 1 | request, peer | unchanged | unchanged |
| 2, 3 | stale data | 0, 0 | request, selected token |
| 4, 5 | stale data | 0, 0 | 0, 0 |
| 6, 7 | guards | unchanged | unchanged |

A zero request selects nothing, even with a nonzero peer. Otherwise the
peer wins when nonzero. QEMU and Renode agreed on all three paths with
Form 0.5.0, QEMU 11.1.4 and Renode 1.17.1. The observed image SHA-256 was
`a4ad32b773a7246017297b75bce8589a65097ba69c5e30e7380a6a6231f7a881`.

**G2 firmware version:** `2.5.1.1.2` (user-reported on December 24, 2026).
Neither QEMU nor Renode ran this firmware.

See [G2 recovery](RECOVERY.md) for the vendor evidence, question for Even
Support and offline Form checks for left, right and simultaneous failures.

**G2 decision: do not flash.** This test does not exercise the x86 Multiboot
entry or provide a G2 loader. Each virtual cold start loads RAM again.
Neither emulator establishes execution on a retail pair, survival of a
power cycle or independent restoration of the original firmware on either
arm. Evidence for native entry and recovery on the actual hardware and
firmware revision must come before any physical trial.
