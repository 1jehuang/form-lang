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
