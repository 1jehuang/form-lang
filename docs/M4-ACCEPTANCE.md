# M4 acceptance: what the gates establish

Baseline: `git show 5deafb4:docs/MILESTONES.md` (the original seven items),
compared with the [current milestone](MILESTONES.md#m4-x86-tso-memory-model-and-fence-proofs-replacing-loom).
Accept the checked model and selected projections within the limits below.
**Do not retire Loom or Shuttle on this evidence.** A gate pass does not
prove that arbitrary kernel executions refine the model.

## Run record, 2026-12-12

From the repository root, on Linux x86-64, with both working trees in use:
Form `1d0298b` plus local changes, trusted framekernel `161a3f07-dirty`.
These are observations of the working trees, not certificates for clean tags.
Lean 4.36.0, rustc 1.99.1 (LLVM 23.1.1 for the assembly probes), herd7
7.56+03 and Verus 0.2026.11.29.f823b28. Neither herd7 nor Verus was on PATH.

```sh
export HERD7="$HOME/.opam/herd/bin/herd7"
export VERUS="$HOME/.local/share/verus/verus-x86-linux/verus"
export FRAMEKERNEL=../rust-kernel
scripts/check-m4.sh
scripts/check-m4-production.sh
```

* **Standalone: exit 0.** The gate built the library and repair module and
  checked 253 declaration reports against the axiom allowlist (`propext`,
  `Classical.choice`, `Quot.sound`). This is not an audit of every declaration.
* **Production: exit 0.** Reran standalone, then checked imports (206 reachable local
  Lean sources), Verus, native instructions and selected HAL and linked BIOS
  paths. It does not boot the image or run the privileged hardware protocol.

## Original requirements

Names below are relative to `FormLang.Sys.Tso` unless otherwise indicated.
**Proved** means a theorem about its specified model under its hypotheses.
**Observed** means a result of these runs, not another theorem.

### 1. Operational x86-TSO and assumptions

**Proved.** [Tso.lean](../FormLang/Sys/Tso.lean) defines shared memory,
per-CPU FIFO flush, newest own-store forwarding and empty-buffer retirement
for MFENCE and atomic XCHG, CMPXCHG and XADD. `step_iff` and
`reach_mem_reachList` justify exhaustive interleaving and flush enumeration
for finite instruction lists. SB, MP, LB and IRIW are instances.

**Observed.** The differential cases in item 6 exercise this semantics.
**Open.** The module header records the Sewell-style abstraction and SDM
gaps, not a machine-checked hardware contract. Assume aligned disjoint WB
words and no arithmetic overflow. No mixed widths, device memory, split locks,
general runtime loops or implicit fairness.

### 2. Reduction to sequential consistency

**Proved.** [SC.final_iff and SC.transfer](../FormLang/Sys/TsoSC.lean)
give equality of reachable **finished, drained** configurations, including
registers and memory, and transfer SC final postconditions. Any finite number
of initially empty-buffer threads may participate if all pass the scan.
A load may also forward from the latest store at a known unchanged address.
`SC.reduction_of_invariant` permits separately proved disciplines.

**Observed.** The axiom audit covers the reduction. The spin example below
uses an explicit projection, not automatic import of SC proofs.
**Open.** No equality of intermediate states, progress theorem from SC, or
blanket transfer of Verus or `Concurrency.lean` proofs to hardware.

### 3. Fence checking, insertion and necessity

**Proved.** `SC.checkSys` tracks the latest store address and register
clobbers. The [opt-in repair](M4.md) preserves sequential registers and
memory and gives checked whole-thread output (`SC.Repair.build_sc`).
[X64.TsoCheck](../FormLang/Backend/X64Tso.lean) matches the entire supported
body and proves decoding separately from SC admission. For a specified
observation and terminating baseline, [SC.Site.witness_iff](../FormLang/Sys/TsoFence.lean)
characterizes outcomes newly possible after deleting one fence.
`SC.dekker_both_needed` witnesses both-zero on deleting either fence.

**Observed.** Five compiled controls passed objdump checks (hazard, alias,
clobber, explicit fence and composed swaps). The decoder agreed with objdump
on 3,649 instructions.
**Open.** `SC.solo_redundant` shows why the stronger demand that every flagged
site be necessary is false for this conservative scan. Rejection is not a
  race witness. Byte equality alone supplies no interleaving proof.
  `X64TsoRefine` now separately simulates supported straight-line native bodies,
  and `TsoPrefix.observable_trace` proves coherent mapped observations at every
  retirement/flush, including the LEA/MOV gap. `TsoControl` adds static-PC
  runtime branches with persistent invariants and projects dynamic executions
  to the existing data semantics. `X64TsoControl.trace_sim` covers TEST/Jcc and
  independently scheduled competitor stores/flushes for its polling/writer
  roles. It uses identity register/address cells, not general allocated code
  and decoded byte execution. Minimal fence selection and a general concurrent
  branch/loop compiler/checker remain open. See `M4-PREFIX.md` and
  `M4-NATIVE-CONTROL.md` for exact contracts.

### 4. Rust atomics and primitive orders

**Proved.** `Rust.contract_iff` exposes the obligation that projected
compiler output match the model for every block. `SC.rust_drained_iff`
covers projected blocks with only SeqCst ordinary stores for both XCHG and
MOV plus MFENCE profiles. [Atomic contracts](M4-RUST-ATOMICS.md) list the
legal order combinations for loads, stores, RMWs and fences and the source
orders to retain per primitive.

**Observed.** 52 Linux x86-64 assembly probes passed, three mutants rejected.
The SC fence used a locked OR on private stack storage.
**Open.** These probes do not discharge the compiler contract, establish
minimal source orders or cover arbitrary optimized kernel callers.

### 5. First framekernel targets

| Target | Proved in the projection | Observed in production gate | Open or assumed |
| --- | --- | --- | --- |
| Spinlock | `Spin.spinlock_plan` exclusion and single-cell publication. `Verus.SpinPlan.refine` places unlock at FIFO visibility. `Linked.certificate` covers a specific retry prefix. | Verus reported 14 verified, 0 errors with production plan definitions. The spurious-success mutant failed. | Manual correspondence between provers and instruction effects. Returning noninterfering service hook, no starvation guarantee. |
| Allocator | `Alloc` revalidates cached picks in a small model. `Pool.unique_owner` and `Pool.no_leak` cover contiguous bitmap allocation under the lock. | 3,817 HAL/Lean pool snapshots agreed. | Inspected frame paths use `FRAME_ALLOC.lock()` in `crates/hal/src/mm.rs`. No production per-CPU frame magazine or batch refill proof. The cached-pick harness is not that protocol. Assume authorized returns and empty fallback stack. |
| IPI quota and wake/kick | `Ipi.quota_bound`, `Ipi.Debt.settled`, `Ipi.BucketCode.Bios.certificate` and `Delivery.idle_resched_progress` cover grants, debt, selected retries and an idle BSP handoff. | 546 debt snapshots matched, four hosted delivery rounds passed. Boottime locked CAS and XADD checks passed. | Debt drain requires fair refill and exclusive payment. Delivery assumes routing and fair service for one eligible task, not arbitrary scheduler liveness. |
| Core scheduling | `Gate.no_cross_tenant_smt` for packed ownership on one physical core. | Lean audit, no separate production core-gate execution check here. | Manual correspondence, not a proof of mitigation effectiveness or full `percpu` code. |

The HAL object matched `refill_at` (162 bytes) and `try_take` (45 bytes).
The linked BIOS matched the inlined `pay_debt` region and the
`SpinLock<PipeBuf>::lock` prefix, rejecting five and fourteen binary mutants
respectively. These checks cover specific retry branches, not arbitrary
loops. The spin prefix SHA-256 was
`e87ff24e38a7bcf4086dfc438da2da597f0b0bcb8d46d52944eb8e44ba9adad4`.

### 6. Differential validation

**Proved.** The enumeration result in item 1 concerns Lean reachability,
not CAT equivalence.
**Observed.** [The driver](../scripts/tso-herd.py) compared projected sets,
not just counts: 58 outcomes summed across 10 X86 `x86tso.cat` and five
locked X86_64 `x86tso-mixed.cat` cases. XADD uses the locked ADD read event
where the result is not consumed further. Separately, all 5,000 native
locked CMPXCHG/XADD samples including return registers were admitted by Lean.

**Open.** This is a selected suite. The separate CAS(1,1) diagnostic on
zero reproduced herd-only `(1,0,1,1)`. Neither operational CAS can supply
the first 1. Adding `acyclic rf | rmw` removes it only in the diagnostic.
The gate permits this known discrepancy and does not filter agreement cases.

### 7. TLB and page-walk ordering

**Proved.** `FormLang.Sys.TsoPaging.shootdown_fresh` reuses M2's `Tlb`
for one writer, arbitrary readers, atomic one-level walks and acknowledged
invalidation. MFENCE drains stores, **not** TLBs. After the publication cut,
[`FormLang.Sys.TsoReclaim.retire_safe`](M4-RECLAIM.md) covers one deferred
leaf, competing writes, stale ACKs, paired PCIDs and in-flight walks.

**Observed.** Hosted HAL and Lean agreed on 100 ACK/retirement decisions.
**Open.** Authentic receipts, coverage of all possible holders, effective
invalidation and no reinstall are required. This does not prove multi-level
walk-cache behavior, DMA or alias exclusion, or whole-tree reclamation.
