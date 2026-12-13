# Form service proof gate

**Development only.** Start with the Lean toolchain on PATH:

```sh
scripts/check-service-proofs.sh
# Optional static witness: existing paired template, not executed or modified
scripts/check-service-proofs.sh .lake/serverless/paired.elf
```

The first command builds the proof dependencies and audits the transitive
axioms of 69 named roots. Only `propext`, `Quot.sound` and `Classical.choice`
are allowed. The optional second command reads an existing ELF, stages two
one-byte requests in memory, observes the expected receipts (42, 255), and
checks adverse mutations. It does not boot a guest or measure performance.
The concrete file verdict is an observation by the Lean evaluator, not a
proof by kernel reduction of every byte of a particular external file.

## What must pass

Authenticated ingress holds the lane lock while launching. It requires
`--service-wire`; standalone `--wire` is a diagnostic for arbitrary gas.
`ServiceCapstone.check` checks both three-tick budget words, guest B's
sentinel (zero, one decrement, one fuel), the linked shim, service image,
receipt slice, layouts, and both input records. The length must be ≤256,
gas must equal length, and each live payload word must fit in one byte. The
external envelope digest still matters. In particular the formal gate does
not replace loader-envelope verification or authenticate the caller.

| Obligation | Evidence | Scope or assumption |
|---|---|---|
| Reconstruct inputs and enforce exact output | `ServiceCertificate.inputs`, `release_iff`, `ServicePolicy.admission_iff`, `ServiceCapstone.proof` | Status 33, exact 119-byte UART transcript under the modeled terminal order. Successful output only. |
| Error paths | `BootFaultPolicy.checked_host_iff`, `malformed_exit`, `short_or_extra`, `reversed`, `fault_as_invalid` | Completed reporting events. Fault/invalid equivalence is intentional. No delivery guarantee. |
| Memory safety | `ServiceBounds.load`, `Guest.Access.no_store`, `ServiceCertificate.certificate` | Every yielded or ordinary low guest body load: result, translation, all eight bytes in the request. Not every supervisor or loader instruction. |
| Switch and preemption | `BootPauseChain.Chain.refines`, `BootResumeMemory.Rounds.safe`, `ServiceBounds.peer_rounds` | First job: linked timer chain. Both jobs: live-register, flag and payload contract. Supported peer actions, cache policy and translations, not arbitrary cross-core activity. |
| Quota | `ServicePolicy.quotas`, `ServiceBounds.conservation`, `Quota.Low.reserve_dispatch` | Either retirement order; row and saved-word preservation between calls. Protected ABI setup, identity hits, serialized dispatch. |
| Erasure | `Scrub.Low.erase_witness`, `both_cleared`, `ServiceCertificate.erase` | Constructed warm callers in either order, arbitrary dirty pages. 2 × 1024 words. First job cleared across the switch. No physical erasure of unrelated copies. |
| No resurrection and bounded calls | `BootIRQBudget.Trace.no_retry`, `retirement`, `ServiceCapstone.progress` | Preserved budget ledger, normalized incoming frames, at most two continuing yields, sufficient dispatch fuel. No assumption that wall time is bounded by guest instructions. |
| Isolation | `ServiceIsolation.same`, `ServiceCapstone.observer` | Same own request implies same returned body result and own instruction count across different peers. The host observer sees only its own successful receipt. No global time or termination equivalence. |

## What the language proves about cost

`ServiceCapstone.progress` derives initial dispatcher state from the same
image and gives at most eight dispatcher calls and 47,172 counted x86
instructions **for the listed segments only**: two guest bodies (≤24,535
with the sentinel), two warm reset calls to RET (22,566), and dispatcher
bodies (≤71). It excludes boot, entry/return glue, quota execution, traps,
serial polling, host work and elapsed time. The runs are separate witnesses,
not one time-stamped or continuously decoded boot. This is not a CPU SLA.

For an expanded bitset of length `n < 256`, `p` set bits:

| Candidate | Modeled x86 instructions, excluding RET | Tradeoff |
|---|---:|---|
| Current general guest, bitset input | `7 + 21n + 17p` | `Guest.Low.bitset_price` and `ServiceIsolation.counted` |
| `BitsetPlan.count` | `4 + 12n` | Only admitted 0/1 words with full gas and zero initial accumulator; not a general VM. |
| Current 1024-word scrub body | 11,270 | 100 bytes with wrapper |
| `KScrub.Plans.paired 512` | 7,174 | 117 bytes with wrapper; staged fixed length |

The bitset improvement saves `3 + 9n + 17p` instructions on represented
inputs. Both read `n` words. `KBitset.Query.lower_bound` proves every correct
deterministic adaptive query tree must inspect at least `n` words in this
representation; it does not cover packed bytes, caches, SIMD or a richer
oracle. The scrub alternative trades 17 bytes for 4096 fewer instructions
per 1024-word body. It is **unsafe as a general replacement**: service setup
also calls the original scrubber for just 14 words. Neither specialization
changes the deployed image, and neither proves global performance optimality.

`ServiceIsolation.count_discloses` is an explicit counterexample to treating
instruction counts as secret-independent. Given public length, subtract
`7 + 21n` and divide by 17 to recover the population. The specialized body
removes this particular dependency. That proves nothing about cache timing,
branch prediction, scheduling, power, or speculative observations.

## Before hardware qualification

- [ ] Derive a single execution from loader and firmware state through every
  fetched entry, fault, timer, resume and terminal path to the actual host
  bytes. Replace warm-entry and separately constructed segment handoffs.
- [ ] Prove both directions of the handler/memory interface for both jobs,
  including live page walks, all stack accesses and arbitrary allowed faults.
- [ ] Relate the actual authenticated wrapper, crash recovery and timeout
  behavior to the formal observation boundary, including rejection and no
  response. Test the trusted implementation independently.
- [ ] Close the timing and shared-resource threat model or explicitly rule
  those observations out of an independently reviewed release policy.
- [ ] Prove code generation, invocation preconditions and whole-artifact
  resource accounting before promoting a specialized candidate; re-pin only
  after review. Apply the broader [completion checklist](COMPLETION.md).
- [ ] Only then benchmark and qualify hardware, update/rollback, availability
  and deployment against [the release criteria](RUNTIME-RELEASE.md).
