# SERVICE observer policy

**Development only.** The supported claim is equality of an owner's decoded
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
