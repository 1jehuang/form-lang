# M4: when a deferred leaf can be reused

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

[Sys.TsoReclaim.retire_safe](../FormLang/Sys/TsoReclaim.lean) covers **one**
retired mapping in a stable root. At a permitted `paging::retire_stale` return,
no scanned CPU can obtain the old frame through this mapping by a hit, eligible
refill, tracked pin or new walk including own-store forwarding. This is not
exclusive ownership, whole-tree reclamation or a liveness theorem.

## Check the receipt

1. `unmap_4k_stale` clears before ticketing. `Run.cut` starts after the clear
   drains, with a shared non-old value and empty writer FIFO. The modeled
   MFENCE represents the locked SeqCst update's drain, not an emitted opcode
   or TLB invalidation. Old hits, walks and ACKs can still exist. Other writers
   may change even that PTE, but **no buffered or future write may reinstall
   the victim before reuse**.
2. `flush_stale` tickets before `flush_root_cpus` or the non-current-root
   `flush_all_cpus_scoped(false)` fallback. Require success, the same root
   and `leaf.seq < receipt.seq`. Tickets saturate. Equality at MAX, timeout or
   request exhaustion cannot authorize reuse. `reclaim_leaf` may still refuse.
3. Invalidate the initiator locally before the remote scan. `tlb::LOCK`
   serializes requests, not PTE writes. Publish a fresh generation for remote
   targets. Sample it **before** responder invalidation, then acknowledge.
   `Round.coverage` uses separate scan observations, not simultaneous or
   monotone ACKs. Delayed, repeated and overwritten ACKs are possible.

## Discharge the assumptions

- `History` needs authentic tickets and a passing scan for a successful later
  flush. Justify retries, lock ownership, SeqCst generations, Release/Acquire
  ACK visibility and coverage of every possible holder. Skipped CPUs must
  start safe, enroll before walking and prune only after full flush. Hotplug
  and racing root sets are not verified.
- Use a one-level write-back PTE, correct tag ownership and `take_pending`
  before reuse. Invalidate both KPTI PCID partners on reuse and every tag on
  a full flush. In-flight pre-flush walks must not commit (`canceled` uses
  ghost epochs). A flush cannot cancel a pin: neither initiator nor responder
  may retain an old pinned reference when flushing.
- Separately exclude aliases, DMA and untracked references. Prove shared
  counts, allocator handoff, speculative access and multi-level walk caches
  elsewhere. `TsoPaging.shootdown_fresh` alone covers only a single writer,
  atomic one-level walks and acknowledged invalidations.

## Reproduce

From Form with Lake, edition-2024 rustc and a trusted kernel checkout
(reference `1a194129`):

```sh
lake build FormLang.Sys.TsoReclaim
python3 scripts/check-tso-reclaim.py "${FRAMEKERNEL:-../rust-kernel}"
```

The harness extracts x86-64 HAL functions, replaces privileged operations with
host hooks and compares retirement decisions to Lean. It checks ordering,
paired PCIDs, full-flush selection and refusal controls including stale ACKs
and late generation sampling. The hosted probe uses the actual `Unmapped`
variant and `hands_out_shared` marker, distinguishing cache leaves from
read-only shared mappings. Counting the modeled reference drops after an ACK
does not verify the allocator or concurrent reference counts.
`partial_flush_stale` shows why cache-only
invalidation is insufficient. This is not a boot or compiler proof. Retain
[other concurrency checks](M4-RUST-ATOMICS.md).
