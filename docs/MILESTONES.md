# Milestones

## M1: Self-hosting

The compiler is written in `Sys`, compiles itself, and is proven equal to the Lean reference compiler. Lean stays only as the proof checker.

1. Calls and a bounded stack discipline (frames, return addresses, depth bound in the cost).
2. Tagged unions and `match` in `Sys`.
3. Arenas and pointer-linked trees, with separation-logic assertions (`p ↦ v`) over `MSt.mem`.
4. Bridge to Std.Do / `mvcgen` so VC generation works on `Triple` goals.
5. Strings, byte buffers and a simple I/O contract (read source, write binary).
6. Port the front end (lexer, parser, AST) to `Sys`, proven to agree with the Lean front end.
7. Port codegen (`compile`) to `Sys`, proven to agree with the stage-0 compiler.
8. Stage 1: the `Sys` compiler, built by stage 0, with the theorem `stage1 = stage0` on all inputs.
9. Stage 2: the stage-1 binary compiles itself, with a byte-identical output check.
10. Remove Lean from the build path and keep it only as the checker. Audit for no `sorry` and no custom axioms.

## M2: Full kernel in the language

The two-tier multi-tenant kernel (see `THEOREM.md`) is written in `Sys`. The capstone theorems hold of the compiled binary, not just of the model.

1. MMIO and CSR intrinsics as `Basic` ops with device-state specs.
2. Add a TLB to the `Sys` ISA. Prove fence necessity there, as is already done on RISC-V.
3. Lower bounds for `Sys` programs on the ISA (`SOptimal` from `Design.lean`).
4. Boot, trap entry/exit and context switch in `Sys`, with exact cost.
5. Page tables and address-space switching (PCID, `switchRoot`), linked to `X86*` models.
6. Allocator, process/tenant table, scheduler (core scheduling and flush policy).
7. Snapshot freeze/thaw/fork in `Sys`, linked to the RustSnapshot theorems.
8. Drivers needed for a real tenant (timer, console, block/virtio, DMA isolation).
9. Syscall surface: implement it and prove it refines the kernel spec.
10. Capstone on the binary: noninterference, exact costs and the assumption ledger, carried through `compile_correct` to the binary.
11. Boot it on real hardware or a VM and check measured costs against the calibrated model.
12. Retire the Rust kernel as the reference, or keep it only as a cross-check.

## M3: Proved leaf routines inside the Rust kernel (framekernel)

Use case: framekernel (`~/rust-kernel`) proves its safe logic in Verus, but the thin `unsafe` HAL layer can only be checked by Miri (runs given inputs, slow) and Kani (bounded, slow). In the swarm those two plus QEMU take most of the agents' check-wait time. `Sys` has no undefined behaviour and `compile_correct` reaches the machine code, so a HAL leaf written in `Sys` needs neither Miri nor Kani and does not trust rustc/LLVM. This milestone replaces individual HAL leaves with `Sys`-compiled ones, one at a time, without waiting for M2. It can run in parallel with M1.

1. x86-64 backend: lower `Isa.Instr` to x86-64 (as `Backend/Rv64.lean` does for RV64), with `compile_correct` stated against an x86-64 model linked to the existing `X86*` files.
2. Emit a relocatable ELF object (`.o`) with one global symbol per routine, using the System V x86-64 calling convention (args in rdi/rsi/rdx/rcx, return in rax, callee-saved registers preserved, no red zone, no SSE). Prove the ABI wrapper preserves `sys_correct`.
3. Rust-side contract: a generated `extern "C"` declaration plus a Verus `external_body` spec in `crates/hal` that is exactly the `Sys` postcondition, so Verus callers use the Form theorem rather than a hand assumption. Record the boundary as a ledgered `Contract` (`Ledger.lean`).
4. First routine: `bulkCopy` (already ported, all `n`, exact cost) as the HAL frame copy, then frame zero. Link the `.o` into `boot-uefi`/`crates/hal` behind a `form-leaf` cargo feature. framekernel gates: `run-qemu.sh`, `rustc-smp4`, `snapshot_o1`.
5. Differential check during the transition: the Rust and `Sys` versions run on the same randomized inputs in a host test and must agree. Retire the Rust version and its Miri/Kani harnesses once the gate is green.
6. Exact cost tie-in: the routine's proved op count replaces its row in framekernel's `docs/hal-cost-manifest.txt`, and generated Lean (`RustHalCostGen.lean`) reads it instead of a hand row. Calibrate against `qemu_kvm` and the `.metal` profiles (`Calibrate.lean`).
7. Next leaves, in order: page-table entry write/clear (needs the M2.5 page-table model), user-memory copy with fault recovery (needs a fault/exception outcome in `Failure.lean` and a fixup-table entry in the `.o`), port I/O and MMIO reads/writes (needs M2.1 intrinsics).
8. Measure: report framekernel's Miri/Kani harness count and agent check-wait time before and after, so the gain is shown with numbers.

Out of scope here: assembly entry/syscall/context switch (M2.4) and cross-CPU memory ordering (no relaxed-memory model yet; framekernel keeps Loom/Shuttle for that).

## Status (2026-12-04)

M1: steps 1-7 done (Sys/Call, Data, Sep, Arena, Wp, WpCtl; Front/*; Stage1/* with
`stage1_spec : CompilerSpec stage1`). Step 8 is now a theorem. Next: stage-2
byte-identical self-compile, then removing Lean from the build path.

M2: steps 1-10 done in first form (Tlb, Bound, Trap, PageTable, Kernel, KSnapshot,
KFork, Syscall, Drivers, KCapstone2 `kernel_ni2`). Step 11: boots on QEMU RV64,
measured 463 RV64 instrs = predicted (backend not yet verified). Gaps: one-level
page tables (ISA lacks shift/mask), frozen tables, shared trap frame.
