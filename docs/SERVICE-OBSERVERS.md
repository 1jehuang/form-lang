# SERVICE observer policy

**Development only.** The mailbox claim is equality of an owner's decoded
responses and final account **given the same initial account and the same
ordered owner commits**. It is not privacy of which requests commit, when
responses appear, or whether the service returns. Do not advertise timing-safe
multi-tenancy on this evidence.

## What is proved

In [KServiceMailboxPrivacy](../FormLang/Sys/KServiceMailboxPrivacy.lean),
`FormLang.Sys.KServiceMailbox.committed_history` relates a logical log to ABI
history and actual final controller words. A successful poll contributes one
frame and one decoded response, including rejection. Overflow is represented
by empty bytes. Offers, idle polls and releases do not add entries. Release
does not erase a commit. The log is not a physical delivery record.

`committed_noninterference` compares two independent finite event lists,
possibly of different lengths. For owner `i`, require equal initial bank
entries and equal `committedFrames` filtered to `i`, including bytes, order
and multiplicity. The conclusion is equality of
[`KServiceSession.view`](../FormLang/Sys/KServiceSession.lean) on
`committedReceipts` and the final bank: the ordered list of own `Response`
values and own `(epoch, fuel)` account. There is no equality requirement on
peer commits or their interleaving. The conclusion omits global order, the
indices of own commits, tickets and slot counts. It does not compare reads
of replies already present at the start.

Two separate paired-image results do not extend this to a running mailbox:

* [ServiceIsolation.same](../FormLang/Architecture/ServiceIsolation.lean)
  compares either tenant's own body response and instruction count for equal
  own jobs in accepted images with modeled runs. `count_discloses` proves the
  original bitset body count determines population given length for represented
  inputs shorter than 256 bits. `specialized` concerns a different body count,
  not elapsed time or the rest of the service.
* [ServiceCapstone.observer](../FormLang/Architecture/ServiceCapstone.lean)
  compares **A's** receipt given equal A input and code, successful checks and
  successful pair releases on both sides. Neither the raw pair nor the joint
  success condition is an owner-only observation.

## What the paired terminal log reveals

The [metered paired run](SERVICE-PROOFS.md#original-paired-template-to-exact-host-release)
has a different observer. It sees **both** receipts, not an owner's mailbox.
[PortObserver.observe](../FormLang/Architecture/ServicePlatformPortObserver.lean)
returns the executed receipt and DONE event log through the debug OUT, total
polls, exit status, the host release decision and unused instruction fuel.
It returns `none` on refusal. It does not expose DMA replies, the CPU, bootstrap
port setup or intermediate effects of an unsuccessful attempt.

* **Successful run.** Fix its fuel and let `j` be its read count. `exact` proves
  another world yields the identical observation **if and only if** it passes
  all three [static checks](../FormLang/Architecture/ServicePlatformPortMatch.lean)
  (original file, ready mode and a schedule of length 782) and its UART
  transmitter-ready bit agrees at indices 0 through `j-1`. It need not be
  assumed to succeed. Initial RAM, scratch and register inputs, permitted DMA
  batches, tenant choice, the other status bits and the entire unused suffix
  need not match.
* **Including refusal.** `independent` requires only equal joint truth of the three
  checks and agreement on bit 5 over the budget prefix of length
  `(fuel - 28529) / 3`, with subtraction truncated at zero. Both observations are then
  equal, even if neither UART ever becomes ready. This is not silence,
  rollback or a cleanup guarantee for a failed attempt.
* **Why the converse holds.** Each [ordered group](../FormLang/Architecture/ServicePlatformPortOrder.lean)
  consists of all status reads through the first ready one, then one byte
  write. The [two rows and banner](../FormLang/Architecture/ServicePlatformPortHistory.lean)
  share one read cursor. The observer can [recover](../FormLang/Architecture/ServicePlatformPortBits.lean)
  the ready indices by counting reads up to each UART write. `trace` proves
  equal successful logs characterize exactly the consumed readiness prefix.
  Equal byte strings or even equal poll totals do not provide this information.

For any two successful runs, even at different budgets, [PortAccounts](../FormLang/Architecture/ServicePlatformPortAccounts.lean)
compares each saved quota and seven ledger words, proves no replay in the
modeled ledger and shows both private arenas read as zero at OUT.
[PortExterior.same](../FormLang/Architecture/ServicePlatformPortExterior.lean)
requires equal flattened requests and equal initial bytes outside the reserved
region for equal DMA replies and final exterior memory. Port equality alone
does not give these equalities. This fixed-pair result neither authenticates
a sender nor proves timing privacy, physical erasure or tenant separation in
the resident service.

## Why equal offers are insufficient

Assume positive global and owner credits, A pending and B first in priority. With B
empty, A commits on the next poll. With B also pending, B commits first under
[`KServiceArbiter.select`](../FormLang/Sys/KServiceArbiter.lean). A can now
be ready in one history and pending in the other. If only one global slot
remained, A cannot commit in the latter history without replenishment.
These cuts need not satisfy the privacy hypothesis. Even with equal eventual
owner commits, availability at an earlier cut can differ.

[`commits_within_two`](../FormLang/Sys/KServiceMailboxProgress.lean) needs a
pending packet, at least two global slots and positive owner credit. It covers
publication on one of the next two polls with arbitrary non-poll events
before and between them. It does not supply polls, a deadline, or a read
before release. [KServiceMailboxBounds](../FormLang/Sys/KServiceMailboxBounds.lean)
`committed_counts` charges one global and one selected owner slot per commit,
including rejects. Exhaustion is not a decoded rejection. The
[offline pilot](../scripts/proof-witness/native/mailbox.h) exposes transition,
no-change and fatal status to a trusted caller, not a proved tenant API.

## Release decision and outstanding checks

For each proposed wrapper and platform revision, record the observer (including
co-tenants), permitted outputs, trusted components, public inputs and retained
state across failures. Authenticate channel ownership, serialize state changes,
publish reply and accounting atomically, and route only the owner's decoded
response. Keep shared state, raw transcripts and diagnostics private. Treat the
final account as part of the proof comparison, not a requirement to export it.

For each additional observable below, either establish a reviewed enforcement
boundary excluding it or specify the allowed disclosure and justify the
resulting contract independently. If an observer can see it and privacy is
required, prove the stronger property for that interface. **Block release on
unresolved rows.** These are proposed acceptance checks, not results.

| Observable | Required review and regression criterion |
| --- | --- |
| Commit order, readiness and retries | Compare model histories with both priorities, peer absent/pending and repeated reads. Match projected responses and final account whenever hypotheses hold. Check that offer/release status, tickets, queue position, retry count and readiness are not silently included in the claimed view. |
| Exhaustion and silence | Cover zero, one and two global slots, zero owner credit, malformed input and overflow. Check exact debit on commits, no synthetic rejection for stalled requests and the conditional two-poll bound. Specify visible timeouts, cancellation and fatal stop separately. |
| Timing and speculation | Include clocks, completion order, interrupts, shared caches, predictors, SMT, transient execution and device contention in the platform review. Require evidence for each exclusion or a model covering all allowed executions. Recheck the count dependency when changing bodies. Equal counts or sampled timings cannot certify this row. |
| Reset and reuse | Check matching versus stale releases within one uptime. Require a recovery specification for interrupted publication, replay, credit renewal, snapshot rollback and delayed releases across restart. Verify no duplicate delivery or stale data exposure under that specification, including device buffers. Without recovery evidence, halt without publication on fatal status and do not resume or reuse uncertain state. |

[`KServiceMailbox.retained` and `stale`](../FormLang/Sys/KServiceMailbox.lean)
concern serialized events without reset or replenishment. A ticket is remaining
credit, not authentication or a restart identifier.
[ServiceReuse.no_stale](../FormLang/Architecture/ServiceReuse.lean) compares
modeled private bytes after completed outcomes and identical restaging with
code length at most 256. It is not a crash, physical erasure or transient-state
proof. See [platform readiness](SERVICE-PLATFORM.md), [service proof scope](SERVICE-PROOFS.md)
and [release requirements](RUNTIME-RELEASE.md) for the separate obligations.
