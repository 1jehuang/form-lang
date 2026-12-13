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

Out of scope here: assembly entry/syscall/context switch (M2.4) and cross-CPU memory ordering (M4 below; keep Loom/Shuttle as implementation cross-checks).

## Verified checkpoints and next gates (updated 2026-12-12)

| Track | Established | Next acceptance gate |
|---|---|---|
| M1: bootstrap | The production compiler is generated from explicit Sys frontend/codegen ports and runs a native trailing-input guard. The regenerated RV64 seed and self-hosted Form compiler reproduce the reference word image byte for byte. Empty output is supported and stale cursors rejected. | The adapters check malformed prefixes and raw records before compilation. Standalone Sys rejection and native compiler ELF self-reproduction remain open. `pipeline_with_length` covers accepted input through the final output-length store. See `M1-ACCEPTANCE.md`; Lean-free rebuilding is not certified runtime release. |
| M2: kernel | The x64 two-job fixture uses separate four-level roots, trap/context save/restore, PIT preemption and selected Form dispatch. Exact linked function bytes are checked. Native body and trap-slice proofs and normalized live-cache load/switch proofs have separate gates. The RV64 UART fixture still measures one 463-instruction payload. | Whole boot/interrupt/loader refinement, byte-addressed CPU/cache fidelity, general Sys kernel/driver integration and whole-kernel calibrated costs remain open. `scripts/check-boot-refinement.sh` checks the current scoped contracts, not all twelve M2 requirements. |
| M3: HAL | `pilot/x86` checks linked copy bytes in a restricted data-memory model. It is a userspace pilot, not a deployed kernel leaf. | Establish the ABI wrapper contract (including preserved registers and stack) before counting a kernel substitution. Keep Rust and its checks until differential and kernel gates pass. |
| M4: ordering | FIFO TSO, locked effects, drained-final SC reduction, conservative fence checking, selected herd and production projections are checked. Coherent native-prefix observations, source static-PC loops and a native polling/writer TEST/Jcc simulation now have separate proofs. | Keep Loom/Shuttle. Fair native two-CPU publication and polling exit now have a sharp five-reader-retirement bound after publication. General native CFG lowering, source-to-byte Rust atomics transfer and progress beyond that contract remain open. See `M4-ACCEPTANCE.md`, `M4-PREFIX.md` and `M4-NATIVE-CONTROL.md`. |

## M4: x86-TSO memory model and fence proofs (replacing Loom)

**Status (2026-12-12): production checks for selected framekernel paths.**
Run `scripts/check-m4-production.sh` for the full gate below. Keep Loom and
Shuttle for cross-checking implementation behavior beyond these projections.
Run `scripts/check-m4.sh` for the standalone model gate from the repo
with Lean/Lake, rustc (x86-64 Linux target), Python 3, GNU objdump and herd7
on PATH (`HERD7` or `~/.opam/herd/bin/herd7` also works). This builds the
production library, audits the M4 declarations, checks Rust assembly, compares
litmus outcomes and checks instruction decoding. The herd driver is a test
only. All theorem names below are in `FormLang.Sys.Tso` unless qualified.

1. **M4.1, TSO.** `Sys/Tso.lean` implements FIFO buffers, own forwarding,
   `mfence` and locked RMW. See its assumptions before applying a result:
   aligned disjoint WB words, no arithmetic overflow, no fairness. The TSO
   thread language does not model mixed widths, loops or device memory.
2. **M4.2, SC reduction.** `SC.final_iff` proves equality of drained final
   states, including registers and memory, for any finite number of checked
   threads. `SC.transfer` reuses SC postconditions. `SC.reduction_of_invariant`
   also permits custom proofs that pending loads read the last store address.
   This is not equivalence of intermediate states, timing, or progress.
3. **M4.3, fence checker.** `SC.checkSys` rejects unsupported code and tracks
   clobbers of the last store address register. Rejection is inconclusive.
   `SC.Site.witness_iff` checks actual necessity relative to an observation
   by exhaustive enumeration with and without one MFENCE. `dekker_both_needed`
   and `solo_redundant` distinguish real and spurious hazards. The x64 backend
   emits `0f ae f0`. `Backend/X64Tso.lean` checks exact bytes of straight-line
   bodies and proves decoding and SC admission separately. MFENCE does not
   invalidate a TLB. Do not infer concurrent x64 execution refinement.
4. **M4.4, Rust projection.** See [atomic contracts](M4-RUST-ATOMICS.md).
   `SC.rust_drained_iff` covers arbitrary projected blocks whose ordinary
   stores are all SeqCst, for either lowering. `SC.rustClaim` makes the
   external compiler assumption explicit. Observed: 52 probes pass, 3
   assembly mutants rejected. This does not prove rustc or Verus soundness.
5. **M4.5, framekernel.** Manual correspondences to `rust-kernel` revision
   `9b2fada` (not a refinement of arbitrary Rust code). Keep the Rust tests.
   * `Spin.spinlock_plan`: exclusion and single-cell publication, arbitrary
     finite CPU count. `Gate.no_cross_tenant_smt`: packed-word ownership on
     one physical core, not the effectiveness of mitigations.
   * `Alloc.no_double_issue`, `Alloc.no_leak`: locked two-frame bitmap and
     cached-pick revalidation. The referenced kernel has no per-CPU frame
     magazines or batch refill. The pick window is a harness, not production.
   * `Ipi.quota_bound`: successful grants under claim ownership, not debt
     sends. `enqueue_before_pick` and `pick_before_enqueue` cover bounded
     idle handoffs with scheduler locking and an assumed interrupt latch.
6. **M4.6, validation.** `scripts/tso-herd.py` compares sets of projected
   final states against herd7. The 10 X86 tests use `x86tso.cat`. The five
   locked X86_64 tests use `x86tso-mixed.cat`. See the separate mismatch below.
7. **M4.7, translations.** `FormLang.Sys.TsoPaging.shootdown_fresh` covers
   one writer, arbitrary readers, atomic one-level walks and acknowledged
   invalidations. `TsoReclaim` extends the cut to deferred user-leaf retirement.

### Production checks and boundaries

`scripts/check-m4-production.sh` requires a trusted `../rust-kernel` (or set
`FRAMEKERNEL`), stable Cargo with cached dependencies and `x86_64-unknown-none`,
GNU binutils including `addr2line`, and Verus (`VERUS` can point to its binary).
Use a Linux x86-64 host. The checks build kernel code, including the linked
release BIOS executable. They do not boot it or execute privileged operations.
A changed compiler layout must be reviewed, not silently re-baselined.

* **Retry loops.** `Linked.certificate` composes the checked BIOS
  `SpinLock<PipeBuf>::lock` retry prefix with the TSO and lock trace proofs.
  `Linked.observed` exhibits a failed CAS followed by successful acquisition
  and publication. Assume a returning, noninterfering service hook. The bucket
  gate checks `refill_at` and `try_take` in the HAL object and the inlined
  `pay_debt` CAS region in the BIOS image. `Ipi.BucketCode.Bios.certificate`
  relates accepted retry branches to quota histories. These are specific
  binary layouts with manually assigned instruction effects, not verified
  rustc, the whole linker, or arbitrary loop decoding.
* **Verus.** `Verus.transfer` states the general simulation obligation.
  `Verus.SpinPlan.refine` projects lock release at FIFO flush rather than
  enqueue. `verified` discharges the trace postcondition in Lean. In parallel,
  `scripts/m4/spin_projection.rs` uses the production `spinlock_plan.rs`
  definitions and its `lemma_trace_inv` under Verus. The translation of the
  common contract is manual. Neither prover trusts a new axiom for the other.
* **Allocator.** `Pool` handles arbitrary bitmap sizes, multi-page carve,
  return and reuse under FIFO publication. Its domain is one contiguous
  region with an empty fallback stack and authorized returns. The HAL test
  compares data operations, not DMA, CoW ownership or a proof of hint caches.
* **IPI.** `Ipi.Debt.settled` accounts for grants, charges, throttling and
  outstanding debt across 256 slots. `drain` requires positive burst and period,
  exclusive payment per slot, and fair refill opportunities. `Delivery` covers
  a remote wake of a single eligible idle BSP task through rescheduling, with
  reliable APIC routing and fair service. Not general scheduler starvation
  freedom. Host tests replace hardware hooks and check both routing paths.
* **Reclamation.** `FormLang.Sys.TsoReclaim.retire_safe` covers competing
  writes, stale ACKs, paired PCID invalidation and in-flight walks under the
  receipt and coverage contract. The old frame must not be reinstalled. It
  does not establish absence of DMA or other owners.
* **Locked litmus tests.** 58 projected outcomes agree over 15 cases. For
  `CMPXCHG` use the real locked instruction. The installed herd7 7.56+03
  rejects `xaddq`, so recover the old value from the read of a locked ADD
  event pair, only when the result has no further use. The native check runs
  actual locked XADD and CMPXCHG, checking 5,000 samples including result
  registers against Lean. Samples are not exhaustive.

**Known discrepancy:** the separate CAS(1,1) diagnostic on a zero word finds
an extra outcome `(1,0,1,1)` in the installed mixed CAT model. Neither
operational CAS can produce the first 1. Adding `acyclic rf | rmw` removes
it in the diagnostic only. No such filter is used for the agreement tests.
Do not claim general equivalence to herd or full kernel refinement.

Native assembly vs. Rust experiment (timings, linked-byte proof, and mutant controls): `pilot/x86/README.md`.

## Co-development with framekernel

Kernel-driven language gaps are tracked in `~/rust-kernel/docs/FORM-CODEV.md`. M3 items map to G1-G4.

G10 (byte memory): `FormLang/Sys/ByteMem.lean` (in the main library). Byte-addressed `BSt`, 8/16/32/64-bit little-endian `ld`/`st` with an alignment precondition (misaligned accesses are stuck, hardware behavior left open). `lower_sim`: for every word program that lowers and every run whose stores write values below `2^64` (necessary: otherwise a word store of `2^64` reads back as `2^64`, the byte store as 0), the lowered byte program runs to a byte state representing the word result at exactly the word cost; `lower_sim_unique`. `raise`/`bcompile`: byte programs with only 64-bit scale-8 accesses compile to the ISA (`lower_raise`, `bcompile_correct`). `bulkCopy8_spec`/`bulkCopy8_words`; `frameZero_spec` (byte base, 8-aligned); `frameZero8 = lower frameZeroW` (word base) with `frameZero8_spec` proved through `lower_sim` and `frameZero8_eq_frameZero`. `Backend/X64Sys.lean`: `gsrun` turns guarded source runs into the safe runs `compile_correct` needs; `bx64_correct`, `frameZero8_x64`, `bulkCopy8_x64` carry both leaves to the x86 model (byte result, ISA result, x86 result). `scripts/x64-obj.sh` emits `form_frame_zero.o` and `form_bulk_copy.o` and runs differential tests (observed, 2000 and 20000 cases). Closed-form x86 counts: `x64_run_loop`, `frameZero8_x64` retires exactly 5639 x86 instructions, `bulkCopy8_x64` exactly `14 n + 7`. Sub-word: ISA `ldw`/`stw` (1/2/4 bytes at a byte address, `getB`/`putB` on the word view), lowered to scale-1 byte accesses (`rdLE_sub`, `rdLE_wrLE_sub`, `lower_sim` under the alignment guard), modeled in the TLB/page-table models with translation, and lowered to x86 `movzx`/`mov r32`/`mov m8/m16/m32` with `compile_correct` (`SubWin`: word in window, aligned, `gp` 8-aligned). `descW_x64` and `form_desc_write.o` (differential, observed 20000 cases). Encoder: `Backend/X64Enc.lean` proves `enc`/`encodeAll` against an SDM decoder `dec` (`enc_dec`, `encodeAll_dec`, `object_decodes`) with mutant controls; `scripts/x64-dec.sh` checks `dec` against objdump (observed 3643 instruction forms). Open: the RV64 backend rejects sub-word accesses; the ELF container and `dec` itself stay trusted.
G5 (FormLang side): `FormLang/Sys/X86Pte.lean`, PTE write/clear + `invlpg` on `X86.Machine` (exact state/cost, TLB effect, clear faults, set maps, unflushed-stale witness). G6 (semantics): fault outcome and fixup tables in `FormLang/Failure.lean` (`Fixup`), `copy_from_user` contract, x86 binding `FormLang/Hardware/UserCopy.lean`. G6 (`.o`): `Backend/X64.lean` emits `__ex_table` (Linux relative `{insn, fixup, write}`, two `R_X86_64_PC32` relocations per entry against `.text`) via `objectLeaf`; `form_copy_from_user.o` is the hand-written leaf `ucCode` with entry `ucTable` (user load `.text+0x1d` to landing `.text+0x33`). `Backend/X64UserCopy.lean`: faulting semantics `FSteps` (user-half loads read a user view, a fault resumes at the table landing, no entry is stuck: `unhandled_stuck`); `uc_x64` proves the x86 run refines `Fixup.UserCopy` (`rax` = `rem`, destination quadwords = `dst`) and `uc_x64_contract` the machine contract (callee-saved, `rsp`, `DF`, physical frame preserved); `uc_obj_table`/`uc_obj_bytes` tie the table bytes to `ucTable`. `scripts/x64-obj.sh` runs a SIGSEGV-driven differential test (4000 cases, ~1800 faulting, observed) and kills two mutants (no table, wrong landing). Open: byte granularity (G10), `copy_to_user` (faulting stores), binding the quadword user view to the x86 page walk, Sys-to-x86 lowering of user accesses (G1), proved encoders/ELF writer.

G9 (FormLang side, partial): `FormLang/Sys/X86Ctl.lean`, CR0/CR3/CR4 and RDMSR/WRMSR as ring-0 intrinsics over `X86.Machine` (ring-3 `#GP`; CR3 write = base PCID semantics when CR4.PCIDE, else full non-global flush of the address space; CR4 PGE/PCIDE flush rules, SMEP/SMAP; EFER.NXE, SPEC_CTRL, IBPB; exact model cost). Open: `lidt`/`ltr`, `swapgs`, `sti`/`cli`/`hlt`, kernel use, lowering (G1).

### G16: frame ABI handoff

`lake exe x64obj OUT` emits `form_frame_abi.rs` alongside `form_bulk_copy.o` and
`form_frame_zero.o`. The frame leaf descriptions supply the names and integer
argument lists. Rust must call them with `extern "sysv64"` even for UEFI. The
HAL checks the generated file against its included copy and pins both ELF
inputs before conversion. `scripts/verify-form-leaf.py` in Framekernel checks
both `.text` sequences in the UEFI image and rejects ABI and object mutations.
This is a drift check, not a proof of ELF/COFF, Rust or the linker. `Audit.lean`
now includes the byte lowering, encoder and six promoted `Sys/X86*` models.

### G8 and G21: explicitly built experiments

`lake build FormLang.Experiments.TsoTicket FormLang.Experiments.TsoWriteback
FormLang.Experiments.SharedSnapshot` checks ticket-lock exclusion and fair
progress, writeback safety in the model, and reference-counted root operations.
`forkUpdate_isolated` preserves the original after editing a detached copy.
Costs count root operations only, excluding payload construction and recursive
reclamation. Neither this nor the linear `KSnapshot` copy model proves constant
cost for production process snapshots or Rust VFS updates.

## M5: Native architectural specification and refinement (in progress)

`FormLang.Architecture` is the Lean-native checked interface. Define a `Spec`
(initial states, enabled actions, allowed transitions with cost, safety and its
inductive proofs) and a state projection. Construct `Certified spec view` with
`program` and `checked`. Lean derives the obligation from that exact `Sys`
generator. For each safe enabled input it must terminate and implement an
allowed step. `Implements.total` and `Implements.refines` transfer this to the
compiled Form ISA, using determinism for every completed run. `Implements.trace`
lifts it to successive calls starting in an initial state with enabled dispatch.

`Example.progress` demonstrates `leadsTo` on compiled calls. `Example.rejected`
proves that adding two instead of one cannot meet the same contract, even at
the same instruction cost. `Snapshot.implementation` checks the existing Sys
snapshot's root write, frame, result register and cost, preserving a reserved
word provided the root is not that word. Build with `lake build FormLang.Architecture`.

Scope: progress at action and completed batch boundaries. `weakFair.progress`
requires an explicit fairness hypothesis. No scheduler fairness is inferred.
Concurrent component/observer composition, stuttering, scoped progress and
counterexample generation are now implemented. `BootProgress`, `BootExecution`
and `BootNativeExecution` connect finite retirement histories through selected
native dispatcher body calls. `BootNativeStop` derives entry and stopping from
initial permissions, live slots, fuel and the keep schedule. `Interleave` proves
SC two-PC serialization under a local mover condition and cost-bounded race
search equivalence. `BootWrapped` transfers wrapped histories under two-slot
interference. `BootCallSite` links the paired SERVICE call site to this wrapper
and its result branch. Open: discharge general native entry and
interference premises from the entire boot/interrupt execution, and require
certificate coverage through the final binary release path. Unregistered Sys
programs are not automatically covered. See `M5-ACCEPTANCE.md`.

## M6: Verified architecture synthesis and design-space exploration (certified component grammars)

`FormLang.Architecture.Synthesis.Family` maps design choices to M5-certified
implementations of one spec and observation map. Supply an exact cost proof
per action, or use `Family.straight` to derive prices from the generated code.
`Family.compiled` ties the quoted cost to the compiled Form ISA run.

`frontier` filters a finite pool by an executable constraint, then compares
all five ISA resource counts. `mem_frontier` proves both directions: every
admissible nondominated entry survives and no other entry does. Equal-cost
entries are retained. `synthesize` attaches membership evidence to each result;
`implementation` extracts the certified Sys generator. The pairwise search is
quadratic. Only `undominated` with a coverage proof extends the result to an
entire family. `optimal_of_bound` instead requires an attained lower bound.

Run `lake build FormLang.Architecture.Lookup`. The example generates lookup
and arithmetic implementations of 4x with optional leading fences. One load
versus two adds is a tradeoff. Forbid loads and the two-add implementation
is optimal even with arbitrarily many fences in the grammar. The contract
assumes a prepared table. This does not price its construction, compare cycles,
or claim optimality over arbitrary ISA programs.

### From examples to a compiled workload

1. Define a `Family` for a common M5 contract. `Family.mix` selects a certified
   implementation per action at generation time, with no runtime dispatch.
2. Give `Grammar.solve` example policies, a fallback for unobserved actions, a
   finite action workload, an admissibility predicate and optional seed policies.
   `Grammar.mem_discover` characterizes the inferred grammar: exactly the
   independent recombinations of observed choices on the workload. It does not
   invent new primitives or prove untrusted snippets correct. Seeds are extra
   candidates, so include any mandatory restrictions in the predicate.
3. Search branches on the first action. A cheap resource-wise lower bound counts
   repeated actions but need not itself be achievable. Strict domination by an
   allowed seed skips expansion. `Grammar.solve_exact` proves the same winner
   membership as exhaustive search, including ties. Unpruned combinations may
   still grow exponentially. Ordering and duplicate counts are not guaranteed.
4. `Grammar.solve_compiled` proves admissibility, nondominance and a safe
   compiled ISA run with exact summed price. `Family.EnabledWorkload` requires
   each action enabled after every permitted outcome. No concurrent interference,
   device timings or binary-level deployment are inferred.

`Dispatch` synthesizes a two-tenant controller from two examples, one optimizing
`Kernel.yield` and one optimizing read-only successor lookup. Neither example
implements the winning combination. Under `Scheduler.ready` (intact two-record
ring and valid current pointer), the winner is componentwise optimal for **all**
finite workloads over these choices. `fair_ticks` covers consecutive dispatches,
not indefinite peeking. For tick/peek/tick, the baseline uses 17 instructions,
6 loads and 2 stores versus 14, 3 and 2. These are Form ISA counts. The general
kernel scheduler is not replaced with this specialization.

Run `lake build FormLang.Architecture.Dispatch` then
`lake env lean --run scripts/Synthesis.lean` for the executable cross-check.

Production synthesis/release remains distinct from this grammar-scoped result.
No physical CPU or Form ISA release profile is approved in `RUNTIME-RELEASE.md`.
A development gate cannot approve a reference model, justify all setup/boundary
costs or certify the exact deployed whole binary merely by passing these tests.
