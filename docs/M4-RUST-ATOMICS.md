# M4: x86-TSO, fences and Rust contracts

**Keep Loom and Shuttle.** These checks cover a memory model and selected
implementation paths, not arbitrary kernel executions or compiler optimizations.

## Run the checks

From the root on Linux x86-64 use the pinned Lean/Lake, Bash, Python 3,
GNU binutils, rustc targeting `x86_64-unknown-linux-gnu` and herd7 (`HERD7`
may name it). `scripts/check-m4.sh` builds and audits the model, runs the
fence and decoder controls and compares assembly and litmus results.
`python3 scripts/check-tso-rust.py` runs just the assembly probes.

The production gate **includes** the standalone gate. Add a trusted Framekernel
checkout, rustup with stable Cargo, cached dependencies, `x86_64-unknown-none`,
`addr2line` and Verus (`VERUS` may name it). It builds the release BIOS and
checks HAL objects, hosted hooks, Verus, native atomics and selected linked
loops. It does not boot that kernel or run privileged protocols. Review every
layout change instead of updating baselines blindly.

```bash
export FRAMEKERNEL=/absolute/path/to/rust-kernel
scripts/check-m4-production.sh
```

For focused prefix, loop, interference and allocation regressions after the
model build, run these additional checks:

```bash
set -e
for test in TsoPrefix TsoControl X64TsoControl X64Guard{Shared,Env,BaseEnv} X64TsoCfgGp{,Fence,Alloc}; do
  lake env lean "scripts/$test.lean"
done
```

## Choose the right ordering claim

[Sys.Tso](../FormLang/Sys/Tso.lean) models coherent, aligned, disjoint
write-back words and nonoverflowing arithmetic. Stores enqueue in a private
FIFO. Loads forward the newest matching local write or read shared memory.
A separate flush publishes the oldest write, even after code ends. MFENCE
and locked XCHG, CMPXCHG and XADD require an empty local FIFO. A locked RMW
acts atomically, including failed CAS. There is no default fairness, mixed
width, split lock, MMIO, speculative or device-ordering guarantee. MFENCE
does **not** invalidate a TLB. See [deferred reclamation](M4-RECLAIM.md).

### Finished and drained states

`SC.final_iff` gives the same **final** registers and memory under TSO and SC
for any finite number of checked threads with initially empty buffers. Use
`SC.transfer` for final postconditions, not intermediate observations or
progress. `SC.checkSys` tracks the last store address register. A later load
can use it unchanged, but clobbering it loses the evidence. Rejection is
inconclusive. `SC.Site.witness_iff` tests one fence deletion against a chosen
observation and terminating baseline. Both Dekker fences matter, but
`solo_redundant` shows a flagged site need not be necessary.

To insert fences explicitly, import `FormLang.Sys.TsoRepair` and apply
`FormLang.Sys.Tso.SC.Repair.build` to the **whole** Sys thread. Never concatenate
separately repaired fragments: a boundary can introduce a store/load hazard.
On `some (q, bytes)` use those bytes, not the original. `none` means reject,
not fallback. This is not the ordinary compiler. Branches, loops, nonempty
assembly, subwords and backend failures are out of scope. `repair_run` preserves
sequential registers and memory, not cost or all relaxed outcomes. `build_minimal`
minimizes inserted pre-load fences among `SC.scan`-passing alternatives with
the same mark and operations. `build_sc` needs all participating threads.
`TsoCheck` checks complete bodies, including `0f ae f0`, and instruction boundaries.

### Finite prefixes and native control

- `X64.TsoRefine` relates each retirement or flush of lowered straight-line
  loads, stores, immediate moves, ADD and fences to a source step or stutter.
  Require matching entry, aligned common GP, ordered queues, fitting data,
  arithmetic and full addresses (`GP + 8*a + 7 < 2^64`) at reachable heads.
  `Prefix.observable_trace` gives one chronological TSO history, not unrelated
  reachable endpoints. It exposes memory and homed registers, not R14 scratch
  or private queues. LEA stutters. MOV samples or enqueues at retirement.
  A competing flush may intervene. `history_transfer` needs a property valid
  for all such stutter-sampled histories. `repaired_sc` is for drained results.
- `Control.Run.project` reconstructs the dynamic effects of immutable images
  with a PC per CPU. TEST saves ZF, so a publication before JZ does not change
  the branch. `Control.Fence.place` checks both branch arms and back edges,
  falling back to marking all PCs if needed. Guards are fences before flagged
  loads and skips elsewhere. `place_safe` requires initially empty queues.
  `trace` erases guard steps while retaining flushes. No CFG minimality follows.
- For pinned pointers, `Base.footprint` confines operands and queue entries.
  `Base.interference` admits outside writes preserving protected cells and CPUs.
  `X64GuardShared` allows shared writes for address confinement if no instruction
  changes a pointer home. `Base.Env.checked_trace` also projects memory updates.
- For **computed addresses**, [Alloc.compile_trace_src](../FormLang/Backend/X64TsoCfgGpAlloc.lean)
  composes `homeO`, guard insertion and `lea T,[GP+8*a]` followed by MOV.
  `Homes.checked` admits the operations above plus jumps and zero tests.
  Require a home for each operand, reserved T/GP, matching `view g` memory and
  source `Safe` on every trace, including arbitrary 64-bit foreign writes that
  preserve CPUs. `safe_lift` carries fit through the transformation.
  `Fenced.load_bytes` additionally needs empty initial queues and admitted
  bytes to prove a drained FIFO and decoded MOV at each native load. This is
  forward simulation, not SC equivalence, spills, paging, coherent instruction
  fetch, arbitrary byte entry, ABI or linked execution.

`TsoControl.Progress.progress` instead concerns one polling reader with an
empty FIFO and one writer always storing one to the same cell, with only such
writes pending. Assume at least one writer retirement, eventual flush whenever
pending and reader retirements on every suffix. After permanent publication,
`five_polls` gives a tight five reader retirements to the exit self-loop: stale
TEST and JZ, then reload, TEST and JZ. This does not bound other events, cycles
or progress against writers that can keep changing the condition.

## Rust atomic mapping

[`Rust.contract_iff`](../FormLang/Sys/TsoRust.lean) requires the actual compiler
projection to equal the selected event model for **every block**, including
operands and order. `reachClaim` assumes this equality. `SC.rust_drained_iff`
requires all ordinary stores to be SeqCst. Acquire/Release alone still permits
both-zero in store buffering. Identical instructions never justify weakening
Rust orders.

| Operation | Orders | Projected x86 events |
|---|---|---|
| Load | Relaxed, Acquire, SeqCst | MOV |
| Store | Relaxed, Release | MOV |
| Store | SeqCst | XCHG with dead result, or MOV then MFENCE with interleaving allowed |
| Swap, fetch_add | All five | XCHG, LOCK XADD |
| Strong or non-spurious weak CAS | All five success, any load order failure | LOCK CMPXCHG even on failure |
| Fence | Acquire, Release, AcqRel | No hardware event |
| Fence | SeqCst | MFENCE or equivalent private locked drain |

“All five” means the load orders plus Release and AcqRel. Ignore copies and dead
scratch only when unobservable. Accept locked OR of zero as a drain only on
private, aligned, writable, nonfaulting stack scratch without flag or red-zone
conflicts. The optimized Linux `AtomicU64` probes reject bare MOV for SC store,
unlocked CAS and missing SC fences. They do not establish Rust happens-before,
arbitrary dead-result lowering, other widths or the kernel target.

### Framekernel obligations

Source orders from the `62f930d7` review, CAS success/failure shown together:

- `spinlock.rs`, `mm.rs`: Acquire/Relaxed CAS, Release unlock including temporary
  release. Only success grants access. `Spin.spinlock_plan` covers exclusion and
  one-cell publication. `Verus.SpinPlan.refine` projects unlock at flush. The
  Verus contract and linked `SpinLock<PipeBuf>::lock` effects are manually
  related. Assume a returning, noninterfering hook. `Pool` covers a contiguous
  locked bitmap, empty fallback and authorized returns. Hold ownership through
  scrub. Cached-pick revalidation is not a production magazine protocol.
- `ipi_bucket.rs`, `ipi_quota.rs`: SeqCst configuration, Acquire reads,
  AcqRel/Acquire CAS, AcqRel debt updates, Acquire polls. Only statistics are
  Relaxed. Check `refill_at`, `try_take` and linked `pay_debt` retries. Grants
  are not sends. Debt drain needs positive burst and period, exclusive payment
  and fair refill.
- `runq.rs`, `linux_abi/tasks.rs`, `percpu.rs`: Release/Acquire for scheduler-locked
  `WAKE_SEQ` and AP entry. Use Release for the reschedule flag, AcqRel for
  swap-clear and IPI increments, Acquire for IPI reads. Charge before sending.
  `Delivery.idle_resched_progress` needs reliable routing and fair service
  for one eligible idle BSP task.
- Core gate: Acquire `CORE_WORD`, weak AcqRel/Acquire CAS, Release/Acquire `HELD`
  and stack slots, AcqRel nesting, Relaxed wait statistics. Preserve release,
  claim, mitigation and token order. `Gate.no_cross_tenant_smt` covers packed
  ownership on one core, not mitigation effectiveness.

### Differential limits

`scripts/tso-herd.py` compares selected **sets** of final states under
`x86tso.cat` and `x86tso-mixed.cat`. XADD uses the locked ADD read event only
when no further operation consumes the result. Native CMPXCHG/XADD sampling
also checks return registers. Neither is exhaustive hardware evidence.
The separate CAS(1,1) diagnostic on zero may find herd-only `(1,0,1,1)`:
neither operational CAS can supply the first 1. `acyclic rf | rmw` removes it
only in that diagnostic, never in agreement cases.

## Separate Rust value contracts

```sh
lake build FormLang.Refine
scripts/form-rust.py path/to/policy.mir --function owns_session --contract policy.lean.in
```

Use trusted text MIR from the intended dependency/cfg build or a Rust library
root (`.rs`, rustc edition 2024). Repeat `--function` to select more. Put exactly
one `-- FORM_RUST_DEFS` marker in a trusted Lean template. State the theorem
independently and inspect its axioms. The driver inserts definitions with
positional `String` arguments and `Bool` or `List String` results and treats
warnings as errors. It models acyclic normal paths over immutable strings,
equality, branches, copies and aggregate returns as lists. Unsupported selected
paths fail. Trust rustc, MIR provenance, parser, translation and successful
copies. No unwind, exhaustion, timing, whole-crate or executable claim follows.
`FormLang.Experiments.RustClosure` illustrates the separate graph coverage duty.
