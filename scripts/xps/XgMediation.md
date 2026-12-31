# A private command image for one joint-owner XG lease

[The owner](XgMediation.form) mediates the **two RAM image changes**
requested by the existing [XG READ lease](XgLease.md). It is not a PCI
adapter. No configuration address, selection, mapping, real endpoint,
physical command, new DMA access, reset, fallback or teardown is provided.
The sole entry in this owner profile is the six-word SysV x86-64 call

```
xgMediate(d, u, m, epoch, serial, now)
```

## Transfer and lifetime

Start only after the actual [joint activation](DualUnit.md) result **10**
with both functions stopped and BME off. Retain the original [joint
root](DualRoot.md), backing, seals, epoch, deadline, IQ completion,
releases and private history. Follow **all** lease transfer rules, including
retiring the old second-page ticket, initially zeroing that page and
`u[20..35]`, and leaving the cold control page `s` immutable. Give this
profile exclusive ownership before any lease step. Do **not** mix calls
with bare `xgLease`, `dualUnit`, `xgDrive`, any helper or any other owner,
even after a refusal. Neither a number in RAM nor a hardware bit proves
that an earlier return occurred.

This profile is solely for private guest RAM, including the already
reserved synthetic register windows. The trusted owner supplies exact
pinned disjoint backing even on refusals, no hidden aliases, one serialized
CPU, no rollback, interruption into competing code, re-entry, substitution,
concurrent writer, reuse or out-of-band access. There is no lock here.
All lease isolation, visibility, timing, endpoint and independent evidence
obligations still apply. In particular SC stays stopped under the original
joint root. Keep the authentic samples, ordered RAM and rights valid
**through the entire call**, including the interval from sampling through
lease return, any store, both readbacks and publication, strictly before
the absolute deadline. Neither origin, elapsed time nor physical behavior
is inferred from matching bytes. The only PCI convention needed for the
new image is the explicit little-endian type-0 byte layout and bit-2 BME
rule below. Nothing here licenses trying that rule against live hardware.

## Additional private slots

Offsets are bytes from `u`, within its existing first CPU-only page.
Indices are little-endian u64s. No evidence field supplies an image VA.

| Bytes | Role |
| --- | --- |
| `0x120..0x127` (`u[36]`) | Initially zero. Private expected lease stage, then busy 254 during a call, or 255 on quarantine. Only this procedure writes it. |
| `0x200..0x23f` | Dedicated 64-byte RAM image for XG `0000:01:00.0`. Initialize once with the exact original off header. No later caller edits. The only mutable field is its aligned **16-bit** command at `+4`, never the adjacent status. |
| `0x400..0x5bf` | Unchanged lease ticket `t`, freshly supplied every call. The separate fresh control header is still at `c = u + 4096`. |
| `0x600..0x807` | Independent 65-word authorization `a` specified below. Immutable for this call, not part of the lease ticket or the endpoint. |

At stages **0** and **7** require a fresh, separately issued and
single-use capability for this exact change. This is an independent
owner decision, not permission to derive the capability from the ticket.
Matching is checked, provenance is trusted. The issuer must attest:

* `a[0..55]`: the **entire** independent [ticket](XgLease.md#independent-ticket)
  byte for byte. This binds the original epoch, `d,u,m`, both RIDs, joint
  RTADDR, DRHD, IQ and DMAR tuple, expiry, tag, stage, serial, tick, class,
  both commands, releases, phase and receipt, plus the exact READ and
  receive prefix, CAP, VS, `c` and SC header. The lease checks these
  against protected history and seals the request, not a renewable range.
* `a[56..63]`: the complete current XG type-0 header, identical to the
  image and `c+192`. Require the existing `xgPci` identity, BAR and
  profile, the original sealed header except for the expected BME bit,
  the exact current command and SC `0x402`. Neither status nor any
  unrelated command bit may vary.
* `a[64]`: exactly `0x10406` at stage 0 for one `0x402` to `0x406`
  command change, or exactly `0x20402` at stage 7 for one `0x406` to
  `0x402` change. No other rights. The high part selects the operation,
  the low word names the target, never used as an unchecked store value.

At **all other stages** supply 520 zero bytes at `a`, even on holds
and confirmations. The owner retires the previous input between calls.
A successful call consumes the serial even on a hold. An old right cannot
be carried forward, and no new right can shorten the lease sequence.

## One call and its result

After `dualUnitArgs` and terminal phase 10, require a live matching
mirror, reserve it as busy and check the frame and right. Enter the real
`xgLease` once with the **original six arguments**. Check its actual
return against the committed stage and busy marker. Only the following
pairs can reach the single `store16` site:

| Prior stage | Actual return | Image operation |
| --- | --- | --- |
| 0 | 1 | Recheck exact `0x402`, write `0x406` once. |
| 7 | 8 | Recheck exact `0x406`, write `0x402` once. |

Immediately `load16` the command and require the exact target. Also require
that *only* bit 34 of the first image qword changed relative to the fresh
input header and that the other 56 bytes still match. After a final busy
check publish the actual result as the new mirror. No other result can
issue an image store. No command is prescribed by the caller or by an old
stage, receipt or saved return.

* **1** and **8** now report the local change and readback only. They are
  **not** on/off confirmation. There is no acknowledgement write, automatic
  open, second lease call or drain inference. A **separate later call**
  must supply fresh independent lease evidence, including the matching
  request serial in `t[34]`, the new command in both samples and the exact
  class. Off confirmation still owes independent drain and quiescence.
* **2..7** retain the [lease sequence](XgLease.md#sequence-and-outputs),
  including holds, one exact READ, consumption only of the approved prefix
  on **5**, and acknowledgement before close. **7** is not a clear request.
  **9** is terminal, stopped and pinned. No result authorizes release.
* **0** means permanent quarantine of *all* spans and any receipt. No
  retry, correction, further step or recovery store. After identifying the
  terminal session a live failure latches `u[36] = 255`, including lease
  refusal, observed busy re-entry and ambiguous readback. The lease may
  already have advanced or poisoned its own state, and the command may
  already have changed. Never infer that zero means no effects. A bad
  argument tuple, nonterminal activation, or already terminal mirror 9 or
  255 returns zero without writing. The owner must still enforce the stop.
  Lost control, missing return, timeout or uncertain evidence requires the
  same containment, regardless of the last visible marker.

There is no extra polling. Progress is conditional on the existing bounded
lease sequence, fresh serials, strict ticks, valid releases, successful
transport outcomes, exact readbacks and all deadlines holding. No claim
of eventual completion, hardware time, physical ordering or safety outside
these premises is made.

## Evidence boundary

The [registered Form laws](XgMediationPlan.form) constrain the actual
entries and cut under the stated handler hypotheses. `Identity`,
`Authority` and `OnlyBme` cover admission and full-image comparison.
`Exclusive` gates the cut. `SingleStore` indexes the continuation by the
actual lease reply, separates both requests from all other results, and
tracks issue, immediate observation, delta check and publication. These
are software trace laws, not an authentication primitive or proofs of the
trusted environment. The [guest observer](XgMediation.inc) independently
constructs rights, uses nonzero status bytes before sealing, checks a
complete mediated lease, and challenges substitutions and stale evidence.
Its damaged branches are separate RAM fixtures. Real hardware behavior
and an injected fault *between* the store and readback are not tested by
those fixtures.
