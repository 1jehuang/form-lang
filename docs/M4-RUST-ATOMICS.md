# M4: x86-TSO, fences and Rust contracts

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

**Keep Loom and Shuttle.** These checks cover a memory model and selected
implementation paths, not arbitrary kernel executions or compiler optimizations.

## Run the checks

From the root on Linux x86-64 use the pinned Lean/Lake, Bash, Python 3,
GNU binutils, `diff`, rustc targeting `x86_64-unknown-linux-gnu` and herd7 (`HERD7`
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
model build, run these checks. The GP tests are also in `check-m4.sh`:

```bash
set -e
for test in TsoPrefix TsoControl X64TsoControl X64Guard{Shared,Env,BaseEnv} X64TsoCfgGp{,Fence,Alloc,Bytes}; do
  lake env lean "scripts/$test.lean"
done
lake build FormLang.Backend.X64TsoCfgGpAuthority
lake env lean --run scripts/X64TsoGpAuthority.lean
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
  For the emitted-byte entry point and exact MOV effects, see below.

### From allocated bytes to TSO words

Use [`Gp.Alloc.emit`](../FormLang/Backend/X64TsoCfgGpBytes.lean) on **each
original thread image**. `none` rejects the body. `Alloc.Images` checks the
entire byte inventory, including guard slots, operand homes, SIB scale and
branch displacements. Start `Fenced.ByteStep` at the projected compiled entry,
with one immutable image per CPU. The running CPU has a byte PC, registers,
ZF and FIFO, not a list of expected instructions. `Fenced.Layout.trace_iff`
proves exact finite-trace correspondence to the instruction-indexed machine:
`dec` supplies lengths and signed displacements relative to the instruction
end. A PC at the body end cannot issue, but pending writes may still flush.
`Alloc.emitted_trace` projects the result onto one original source history.

[`Alloc.certified`](../FormLang/Backend/X64TsoCfgGpMemory.lean) adds `Entry`:
an aligned 64-bit GP, matching `view g` memory, 64-bit aligned-cell values
and homed registers, and empty initial queues. Keep the original `Safe`
obligation, including across all permitted foreign memory updates. For every
finite schedule, with no fairness or loop bound:

- `Sample.decoded` excludes subword and stack accesses. `Sample.address`
  recovers the original PC and operands, the preceding scaled LEA bytes and
  the exact `GP + 8*index` in R14. All eight bytes fit without wrapping and
  stay within one 64-byte block and one 4 KiB page.
- `Sample.load` reads the current shared word with an empty FIFO. A peer may
  publish **after** LEA and **before** MOV. `Sample.store` appends the exact
  address and untruncated source value to the FIFO, not to shared memory.
- At sample `k`, every pending word has a matching source store site and
  payload in the strictly earlier `ss.take k` on that same history.
  [`Fenced.Cells.local_effect`](../FormLang/Backend/X64TsoCfgGpWords.lean)
  proves that only a FIFO-head flush changes shared memory in a local step.
  Its byte view writes the eight little-endian lanes and preserves every
  other byte. This view does not schedule the lanes separately.

**Hardware preconditions.** Require valid nonfaulting instruction and data
mappings, immutable coherent code, aligned atomic 64-bit access to coherent
write-back RAM, and no aliases between distinct modeled cells. All competing
traffic must respect this word abstraction. Foreign events may replace any
data values with 64-bit words while preserving CPUs. Address bounds alone do
not prove page permissions, cache type, physical routing or device ordering.
No MMIO, mixed-width traffic, spills, arbitrary byte entry, ABI, linked loader
or SC equivalence is covered.

The gate independently disassembles the allocated store/MFENCE/load loop and
checks operands, widths and the backward target. The Lean regression executes
one byte-level iteration with an intervening peer write, rules out issuing
MFENCE while a store is pending, and rejects changed REX.W, scale, fence,
relative target, truncation and suffix bytes. A separate ADD-computed address
test confines every decoded access to bytes 4096 through 4151.

### Authorize GP data attempts before retirement

[`Alloc.Authority.certified`](../FormLang/Backend/X64TsoCfgGpAuthority.lean)
keeps `Images`, `Entry`, `Safe` and the same finite `ByteStep` traces. It adds
source word confinement and **one stable caller grant**. At any sample of any
CPU, `decoded` inspects the next MOV's byte PC and address register, while
`publication` independently inspects the FIFO head. Both can select attempts
at once. Neither requires permission, retirement, a flush or even a successor
state. `History.attempts` proves [`Runtime.Memory.Valid`](../FormLang/RuntimeMemory.lean)
with limit `2^64`, width eight and alignment eight for each such attempt.

- Choose `Window.reads` and `Window.writes` as separate counts of words starting
  at GP. `Confined` bounds each original source address index at its load or
  store PC, including after interference. Use `confined_of_inv` for a custom
  invariant, or [`check w cap s`](../FormLang/Backend/X64TsoCfgGpAuthoritySource.lean)
  for a finite, conservative check. It verifies initial operands and all CFG
  assignments against inclusive register bounds, including ADD sums. A load
  result must admit every 64-bit word. `check_sound` derives **both** `Safe`
  and `Confined` given `Entry` and fitting windows. Failure is inconclusive.
- `Owns` requires a live allocation containing both windows without wrap and
  a matching token carried via GP. Each nonempty window needs its respective
  permission. Every byte of the read window must already be initialized.
  Write-only output bytes need not be. `checked` combines the source check
  with `Owns`. For decidable initialization, `checkGrant_iff` and `every_attempt`
  give the executable-check interface. The checks do not install a mapping,
  mint a token or prove that external metadata is truthful. Keep the grant,
  mappings, permissions and guaranteed initialization stable through all
  competing writes and **until publication**, even after the body ends.
- `History.cells` covers even non-head entries at index `k`. Each has current
  write authority and matching source provenance in `ss.take k`. On the same
  trace, `History.enqueued` recovers a decoded store actually issued by that
  CPU at some `i < k`, its source operands and exact append at `i+1`. Identical
  writes need not have unique witnesses. `History.flush` gives the authorized
  FIFO-head publication and byte frame without assuming it occurred.

[`check-m4.sh`](../scripts/check-m4.sh) runs the [executable regression](../scripts/X64TsoGpAuthority.lean)
and the [namespace audit](LEAN-REFERENCE.md#building-and-checking-proofs).
The regression checks a 45-byte image with a peer update between LEA and
MOV, an ADD-computed destination, two queued stores, scratch reuse and a
flush after halt. It also stops traces
immediately before the load and first store. A stale token, dead grant, missing
read or write permission, missing last input byte and one-byte-short region
are rejected and still yield actual invalid attempts. In particular,
`stale_at_flush` exhibits the old queue head under a different allocation
token. Authority at enqueue alone cannot justify publication.
This covers modeled data RAM only, not instruction-fetch authority,
arbitrary foreign agents, revocation, allocation reuse, page-table checks
or fault handling.

### Polling progress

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
