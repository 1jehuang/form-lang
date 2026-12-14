# Paired SERVICE platform readiness

**Blocked.** The [freestanding guest](STANDALONE-BOUNDARY.md) is not a
qualified physical service. From the repository root, with Python 3:

```sh
python3 -B scripts/check-service-platform.py             # JSON, exit 1
python3 -B scripts/check-service-platform.py --self-test # regression, exit 0 on pass
```

The report always returns `ready: false`. `sources` maps each path to its
observed SHA-256 (null if unavailable) and `matches_snapshot`. `blockers`
contains eight entries, each with `source`, `observed` and `unmet`. Only an
exact byte match permits the associated observation. A changed or unavailable
source makes that observation null without removing any blocker. The self-test
requires the current snapshot and checks simulated missing and substituted
digests for every file. Its success means refusal works, not that hardware
passed. There is no approval input or deployment path.

## What remains to establish

The objective is safe, isolated paired processing across all allowed executions
of a specified physical x86 system. There is no approved system here, no
comparison against competing implementations and no cycle or latency claim.
The following are **open preconditions**, not restrictions inferred about a host.

| Boundary | Why the source observation is insufficient |
| --- | --- |
| One CPU | A single emulated CPU does not establish that secondary cores and SMT siblings stay inactive, including after wake or reset. |
| Boot trust | A Multiboot entry assumes a loader. Verify the firmware chain, loaded bytes, fixed memory layout and processor state through handoff. |
| DMA | Disabling virtual firmware DMA does not inventory or confine physical bus masters. Cover early boot, operation and teardown. |
| Interrupts | PIC masks do not guarantee timely IRQ0 delivery or account for nested events, faults, NMI or firmware intervention. |
| Device ownership | COM1 and emulator debug exit are not authenticated request and reply channels. Establish exclusive control, routing, bounded I/O and failure behavior. |
| Resets | A slot reset is not power loss. Establish recovery, replay prevention, durable accounting and erasure before reuse, including device buffers. |
| Timing and speculation | Own-result isolation is not constant time. The bitset work count can reveal population. Account for shared resources and transient execution or independently justify exclusions. |
| Review | A toy policy cannot qualify SERVICE. Bind independent review to the exact platform revision, artifacts, threat model, tests and unresolved assumptions. |

The script reads six fixed files in a trusted, stable checkout. It does not
execute their contents, probe a host, build an image, boot a VM, check proofs
or validate signatures. Hashes identify the text behind the observations,
not a trusted build or an exhaustive inventory. Revisit the observations and
regressions before updating any snapshot. See [proof scope](SERVICE-PROOFS.md)
and [release criteria](RUNTIME-RELEASE.md) for separate obligations.
