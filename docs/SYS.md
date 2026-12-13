# Sys roadmap

Design: Lean-native. Lean is the compile-time metalanguage, `Sys` emits
`Stmt`, `compile_correct` gives ISA behaviour and exact cost.

## Done
1. `Exp`/`Sys` builder, staging (`unroll` = free compile-time loops).
2. Extraction is the identity on meaning: `sys_correct` via `compile_correct`.
3. Proof rules: sound interpreter, exact straight-line cost, exact loop rule,
   cost-exact Hoare triples that transfer to the ISA.
4. `simp_cost` for straight-line code (kernel evaluation, no native code).
5. Layouts with in-bounds theorem.
6. `bulkCopy` (all `n`) and `snapshot` ported with full specs.

## Next
- Std.Do / `mvcgen` bridge: `WP` instance for a runtime-state view so VC
  generation works on `Triple` goals (`Sys` itself is a generator, so mvcgen
  applies to the semantics, not to `Sys` directly).
- Calls and a stack discipline (bounded depth), tagged unions + `match`.
- Separation-logic assertions (`p ↦ v`) over `MSt.mem`, reusing `Separation.lean`.
- MMIO and CSR intrinsics as new `Basic` ops with device-state specs.
- Lower bounds on the ISA for `Sys` programs (reuse `Design.lean` `SOptimal`);
  `snapshot` needs a TLB in this ISA to make the fence provably necessary
  (it is already proven necessary in `Snapshot.lean` on the RISC-V model).

## Self-hosting path

`Stage2.NativeBootstrap.compiler` is a Sys program. The committed RV64 seed
compiles its printed source and the resulting ELF repeats the build. Stage zero
is used for independent reference regeneration only. See the [native fixed
point](M1-FIXED-POINT.md) for the exact proof and machine assumptions.
