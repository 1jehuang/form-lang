# M4.4: Rust atomic orders at the x86-64 boundary

Run `lake build FormLang.Sys.TsoRust` and `scripts/check-tso-rust.py`.
`FormLang.Sys.Tso.Rust.contract` takes a projected compiler output function.
`contract_iff` states exactly the foreign obligation: for **every block** the
emitted TSO events equal the configured `model`. `reachClaim` transfers
reachability under that ledger entry. It does not discharge it. In particular,
identical x86 instructions do not license relaxing Rust source orders.

| Operation | Accepted orders | Projected events |
|---|---|---|
| load | Relaxed, Acquire, SeqCst | `mov` (TSO load, own-buffer forwarding) |
| store | Relaxed, Release | `mov` (FIFO enqueue) |
| store | SeqCst | `xchg` with dead result, or separate `mov; mfence` profile |
| swap, fetch_add | all five | `xchg`, `lock xadd` respectively |
| compare_exchange, compare_exchange_weak | all five success, any load order failure | `lock cmpxchg` even on failure |
| fence | Acquire, Release, AcqRel | no hardware instruction |
| fence | SeqCst | `mfence` event, including equivalent private locked operation under the module assumptions |

All five means Relaxed, Acquire, Release, AcqRel and SeqCst. TSO preserves
load-load, load-store and store-store order. Ordinary stores can still be
pending at subsequent loads. `acqRel_observed` shows both-zero in that case,
while `sc_fence_forbidden` and `sc_store_forbidden` exclude it in the specified
Dekker tests. `weakStore_rejected` uses that difference to refute a compiler
mapping SC stores to bare MOV. `rmw_blocked` and `cas_failure` concern `exec1`,
not retry progress or source-language synchronization.

## Framekernel order requirements

These are source contracts to retain, not proofs of minimality or algorithm
correctness. Paths below are relative to `../rust-kernel/crates` (local tree
based on `62f930d7`). CAS orders are success/failure.

| Primitive | Requirements and scope |
|---|---|
| `hal/src/spinlock.rs` | Lock and try-lock CAS Acquire/Relaxed. Unlock and temporary release use Release store. Only success permits protected access. |
| `hal/src/mm.rs`, `modelcheck/tests/loom_frame_alloc.rs` | `FRAME_ALLOC` issue/free use the same spinlock handoff. Keep exclusive ownership through scrub before exposure. The inspected allocator uses the global lock. For per-CPU caches require exclusive local access and refill/return under that lock, or a separate Release publication and matching Acquire consumption. No new lock-free refill protocol is certified here. |
| `hal/src/ipi_bucket.rs`, `ipi_quota.rs` | Keep bucket configuration stores SeqCst, reads Acquire and last/token CAS AcqRel/Acquire. Debt increments/decrements AcqRel and polling Acquire. Charged/throttled statistics Relaxed only, not publication. |
| `kernel/src/runq.rs`, `linux_abi/tasks.rs`, `hal/src/percpu.rs` | Publish `WAKE_SEQ` under scheduler lock with Release, sample with Acquire. AP entry permission Release/Acquire. Resched flag Release store and AcqRel swap-clear, IPI count AcqRel increment and Acquire read. Charged kick must charge before sending. Delivery, APIC ordering and absence of lost wakeups are separate obligations. |
| `hal/src/percpu.rs` core gate | `CORE_WORD` Acquire read and weak CAS AcqRel/Acquire. `HELD` and stack slots Release/Acquire, nesting counter AcqRel RMW, waits statistic Relaxed. Preserve release, claim, tenant mitigation, token order. Mitigation is not a Rust atomic fence. |

## Regression boundary

Observed with rustc 1.99.1 (`58cf8f9c3`), LLVM 23.1.1, `-O`, Linux x86-64
SysV: 52 probes, including all order combinations above on `AtomicU64`,
standalone fences and two store/fence/load blocks. SC store used exchange.
SC fence used `lock orl $0, -64(%rsp)` rather than literal `mfence`. The check
accepts either barrier and rejects bare MOV for SC store, unlocked CAS and
missing SC fence. It intentionally fails on changed register allocation or
new instruction sequences pending review. It checks assembly, not linked bytes
or the kernel target. No inference to red-zone-disabled builds, other widths,
dead-result RMWs, wrapping arithmetic, fetch_sub, configuration consistency
across multiple words or arbitrary optimized callers. See the module header
for the projection and machine assumptions.
