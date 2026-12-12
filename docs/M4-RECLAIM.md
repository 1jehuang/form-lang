# M4 deferred leaf reclamation

From form-lang, with a trusted adjacent rust-kernel checkout (inspected
`5f8feb9a`, same relevant sources at `ef64aba5`), run:

```sh
lake build FormLang.Sys.TsoReclaim
scripts/check-tso-reclaim.py ../rust-kernel
```

`FormLang.Sys.TsoReclaim.retire_safe` concerns **one deferred leaf**, not
whole-tree teardown. At any projected return of `paging::retire_stale` where
`may_retire` allows release, for every scanned CPU and every PCID including
both KPTI partners, neither a hit, an eligible outstanding refill, a tracked
pinned reference nor a new forwarded walk through this mapping can supply
the old frame. The endpoints may include arbitrary further steps before
reuse. This is not a proof that no other mapping references the same frame.

## Trace correspondence

* `unmap_4k_stale` takes its ticket after clearing. `Run.cut` obtains the
  shared non-old value and empty writer FIFO from `TsoPaging.ordered_invariant`
  and `retired_visible`. `mfence` represents the drain required by the locked
  SeqCst ticket update, not an assertion that rustc emitted that instruction.
  Earlier interleavings are abstracted at this cut, with arbitrary old cache
  and walk contents. From there any writer may enqueue and drain new values
  even at the same address, including while other writers seek shootdowns.
  `issue_tso`, `drain_tso` give the concrete FIFO steps. `start` uses `xl`
  on `view` with own forwarding. `finish` may be arbitrarily delayed or
  replayed. `canceled` proves the epoch test rejects a pre-flush completion.
* `flush_stale` takes a ticket before `flush_root_cpus` or the non-current
  root fallback `flush_all_cpus_scoped(false)`. Both invalidate the initiator's
  whole TLB before `flush_page_targets`. `ticket` models saturation, not
  wrapping. Strict comparison implies the correct order even at MAX.
* `tlb::LOCK` serializes requests, not PTE writes. `publish` is the fresh
  request counter, `readGen`, `respond`, `ack` split `tlb_protocol::respond`.
  Persistent responder sets permit delayed and repeated ACKs. The proof does
  not rely on monotone ACK cells. `Round.coverage` derives coverage from
  `tlb_ack::blocks` over distinct observations, not simultaneous final ACKs.
  The no-target path needs no generation. A failed round cannot license
  retirement. `release_example` constructs a successful two-CPU history.

## What is trusted

* `History` requires authentic tickets and a successful same-root later
  flush to project to a passing scan with local invalidation and a published
  request for the remote branch. This abstracts lock ownership, retries,
  SeqCst generation operations, Release/Acquire ACK visibility and control
  flow. Request exhaustion must fail closed. No liveness or compiler proof.
  CPU projections overapproximate interleavings independently. The fixed
  scan domain must include all possible holders. A skipped CPU must really
  be outside scope: initially safe if absent, enrollment before walk, and
  pruning only after full flush. The racy root-set implementation and hotplug
  are not verified here.
* One-level WB word PTE, stable logical root, correct tag ownership and
  `take_pending` before reuse. A full invalidation must cover all tags and
  prevent old walks from committing (epochs are ghost state). Reuse must
  invalidate the pair. Trusted hardware and pin discipline: no responder
  flush or initiating local flush while this CPU retains an old pinned
  reference. No speculative data access, DMA or untracked reference proof.
* The frame is detached from this mapping. No pending or future write may
  reinstall the victim before reuse. Alias exclusion, shared counts, linear
  ownership, multi-level paging-structure caches and allocator handoff remain
  separate obligations. `reclaim_leaf` may further refuse a release.

## Executed checks

The script copies HAL modules to scratch and extracts the x86_64 paging
functions verbatim rather than running host fallback stubs. It executes
production ticketing, retirement, generation cells, responders, scans and
retry glue with deterministic host hooks for page tables, allocator, IPI and
hardware. It checks adapter ordering textually where privileged execution is
not possible. It compares 100 ACK/retirement pairs against the Lean probe,
checks all nonzero kernel PCID pairs and four full-flush capability cases,
and requires seven independently compiled mutants to fail their designated
assertions (saturation, root mismatch, timeout, old ACK, late generation
sample, omitted partner, insufficient full flush). `partial_flush_stale`
also exhibits the cache-only walk hazard. These checks are not QEMU or a
refinement proof of the entire HAL. Keep production concurrency tests.
