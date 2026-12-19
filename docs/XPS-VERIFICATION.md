# How far to verify the XPS

**The shared scanner is proved under a restricted machine model. Next, prove
the OS reply under explicit machine and I/O assumptions.** Neither step
requires rebooting the laptop. A real firmware run would answer a different
question: did this particular image run and return on this particular Dell?
It would not prove the scanner correct or make a physical service safe.

| Goal | What we have | What would finish that goal |
| --- | --- | --- |
| Check one observed Linux reply | [Done for the recorded snapshot](XPS-UEFI.md#evidence-on-the-reference-laptop). Form checked all 64 bits and Lean replayed the receipt. | Stop here for this question. The 430,991 pages count a normalized input, not available RAM. |
| Trust the scanner on **every** supported input, including rejection | [Proved both linked loops and the clip adapter](#first-proof-the-shared-scanner), including termination and all 13 refusal edges. | Discharge the [machine and selector assumptions](#assumptions-and-limits) for stronger claims. |
| Trust either application end to end under contracts | Tested the OS relay on Linux and Form Kernel. Tested the EFI application with doubles and OVMF. | [Prove the chosen caller](#two-callers-two-contracts). Do not make the other caller a prerequisite. |
| Observe a real Dell firmware return | Not observed. | Optional, separately authorized, attended test of the returning probe only. |
| Run an isolated physical service | **Blocked.** This is a different program and trust boundary. | [All eight platform obligations](#separate-decision-physical-service), including independent release review. Do not boot the guest image on the laptop. |

## First proof: the shared scanner

**Proved for the linked bytes under the machine contract below.**
[Map.form](../scripts/xps/Map.form) supplies a **1,069-byte contiguous slice**:
21 bytes of `clip`, 167 of `overlaps` and 881 of `mapSummary`. The
[receipt producer](../scripts/xps/scan.py) quotes that slice as independent
byte literals. Native Form checks `SXSame` against the byte projection of
the *same named programs* used in the execution proof. It does not accept
a disassembler listing, a matching hash or an arbitrary program with those
bytes as a substitute for that proof.

[`smLinked`](../FormLang/XpsMap.form) combines the byte equation with
`SOContract` and `SMContract`. Unlike [`pageScan`](../FormLang/XpsPage.form),
`sxMapRun` starts with the four machine words `base, size, stride, version`,
not a validated history. The caller can use any postcondition implied by
`SMPost`. `smRunPost` recovers `SMPost` itself. The result is:

* **All ones** if and only if the input has no valid header paired with a
  complete memory-backed history. Refusal gives either an invalid header
  or the first faulty row after a certified prefix. No partial total escapes.
* **Zero** for a valid map with no eligible page. Otherwise the word is
  `count * 2^32 + least_page`. Select type 7 with the runtime bit clear,
  intersect with `[1 MiB, 4 GiB)` and count distinct 4 KiB pages. The count
  is not a contiguous length. The scanner never follows a described address.

### How the proof reaches both returns

1. [`SXRun`](../FormLang/XpsMachine.form) uses the least set of states
   closed under the block rules. A back edge needs a finite derivation,
   not an assumed successful trace. Instruction constructors pair bytes
   with effects. Block lengths, signed targets, branch predicates, local
   slot access and nested calls are obligations of the execution proof.
2. [`sxHeaderRun`](../FormLang/XpsHeader.form) covers the first 346 bytes
   of `mapSummary`. Nine rejection branches check version 1, non-null base,
   positive size, at most 64 KiB, no wrap, stride at least 40, eight-byte
   alignment of base and stride, exact division and at most 1,024 rows.
   Both divisions are defined when reached. Header refusal needs no
   descriptor load. Success derives [`XBuffer`](../FormLang/XpsBuffer.form).
3. The [remaining 535 bytes](../FormLang/XpsMapCode.form) form 22 blocks.
   [`smValidate`](../FormLang/XpsValidate.form) and [`smUpdate`](../FormLang/XpsUpdate.form)
   use `base + i * stride`. Every load requires its full width in range:
   4/8/8/8 bytes at offsets 0/8/24/32 respectively. The four row errors
   are misaligned physical start, zero pages, end above `2^52` **pages**
   and overlap. Equality at that endpoint is legal.
4. [`sxOverlapsRun`](../FormLang/XpsOverlap.form) revisits only earlier
   rows in that same memory. The empty prefix returns 0 without a load.
   Otherwise 0 means separation and 1 witnesses a page in both the current
   range and the earlier union. Adjacency is allowed. Runtime and ignored
   rows participate in conflicts even when they contribute no selected pages.
5. [`scExecute`](../FormLang/XpsClip.form) calls the selector and packs
   its register pair. The update proves all four minimum/count cases.
   [`smAdvanceRun`](../FormLang/XpsAdvance.form) either decreases the
   remaining row budget or finishes with a complete [trace](../FormLang/XpsTrace.form).
   The shifts cannot discard live bits and the halves are disjoint
   before the final OR. All 13 refusal edges lead to the same bad return.
6. [`smUnique` and `smNoFault`](../FormLang/XpsUnique.form) identify the
   physical history at every index, including filtered rows, and exclude a
   fault anywhere in an accepted prefix. [`smClassify`](../FormLang/XpsExact.form)
   separates validity from execution. `smRejectOnly` and `smSentinelOnly`
   prove both directions of rejection. `smPayloadOnly` fixes the word for
   **any** independently certified full summary, `smSafe` makes it strictly
   smaller than all ones, and `smSameWord` rules out two different results.

### Assumptions and limits

* This is a restricted x86-64 semantics, not a general decoder or a CPU
  conformance proof. Assume a legal SysV call, the checked bytes and targets
  installed and executable, stable translations, a writable disjoint private
  stack with space for all nested frames, and no asynchronous interference.
  Saved words, stack restoration and scratch registers use the model's frame
  projection, not a theorem about physical stack mappings or page faults.
* [`SMInput`](../FormLang/XpsRows.form) requires field values only at actual
  descriptor starts, and only if the header admits reads. Supply a stable,
  readable span in that case. `SXMem` projects unsigned little-endian words by
  address and width. Real memory must implement those projections. A well-shaped
  pointer into unmapped memory is **not** a malformed descriptor the scanner
  promises to reject safely.
* The selector target is seven padding bytes beyond the slice. The receipt
  specializes `leaf` to `XReaches @image d` using `pageEngine` from the real
  [selector](../FormLang/XpsPage.form). The doubling law has the concrete
  witness `xTwice, xDouble`. The selector proof is for the reflected Form ISA.
  The gate regenerates and compares its entire **984-byte ELF object**, including
  the 243 bytes at `form_page`. This is not an independent native Form proof
  of the x86 semantics of every leaf instruction. See the separate
  [Lean references](XPS-UEFI.md#independent-checks-and-controls).

### Reproduce the scanner receipt without booting

Use the [build prerequisites](XPS-UEFI.md#reproduce) in a trusted checkout.
This mode does not run the linked images, start a guest, read firmware or
collect a host map.

```sh
export PATH="$HOME/.elan/bin:$PATH"
python3 -B scripts/xps/check.py --scanner-only
```

[`SFReceipt`](../FormLang/XpsCases.form) includes the universal result and
four executions with equality at RET. The first three use one 40-byte type-7
row starting at physical page 0, with attributes clear. The buffer address
is a model coordinate, not a pointer dereferenced by the test harness.

| Native Form witness | Input | Required 64-bit result |
| --- | --- | --- |
| `sfSuccess` | 257 pages | `0x0000000100000100` (page 256 only) |
| `sfEmpty` | 256 pages | `0x0000000000000000` |
| `sfReject` | 0 pages | `0xffffffffffffffff` |
| `sfRefuse` | All four header words zero, arbitrary memory | `0xffffffffffffffff` |

**December 19, 2026:** fresh PE, ELF twin and relay shared the same
3,200 text bytes, SHA-256
`8e0870e3038dda7413d9e4e3a32bcd7d3443ce886a7230695c5a79a84e858658`.
[Independent Lean replay](../scripts/TermReplay.lean) accepted **310,629
actions, 1,555 declarations and 637 theorems** for this scanner receipt.
It rejected a target missing 24 bytes at `linked` and a false claim that a
successful payload equals the sentinel at `smSafe`. Native checking rejected
12 byte changes at `linked`, including call, load, comparison, back-edge and
bad-return changes. Four displaced symbols failed the layout check. These
are private data or proof mutations, never executed code.

The combined root retains all selector instructions and proofs through
`pageEngine`, omitting unused snapshot and reply imports. Independent
standalone replay also accepted `XpsMap` (1,277 declarations, 556 theorems),
`XpsCases` (1,351 and 613) and the full `XpsPage` (787 and 461). The
[proof-sharing lemma](../FormLang/XpsLive.form) uses equality transport,
not an axiom or a change to the verifier limits.

Separate checks changed each of the four expected results above. All four
private proofs failed at their own declaration. The unchanged Linux ELF
also passed 150 [public fixture calls](../scripts/xps/native.py), the same
example outcomes, an unsorted disjoint map and a late conflict after a
nonempty prefix. These runs are regression tests, distinct from the
[observed Linux reply](XPS-UEFI.md#evidence-on-the-reference-laptop). They
are not proof of the model or evidence of a Dell firmware return.

## Two callers, two contracts

The relay does **not** receive a map from the EFI program. They call the
same scanner on different inputs. There is no proved or observed handoff
from Dell firmware to Linux here.

### OS reply

* [Handoff.form](../scripts/xps/Handoff.form): prove the linked receive
  loop handles partial input, one eight-byte length, at most 49,152 bytes,
  a fixed 48-byte stride and EOF. Separate exit 2 (framing), 3 (invalid
  scan) and 4 (empty selection). None should attempt a reply. A stream
  that never supplies data or EOF needs a progress assumption.
* For a positive result, connect [XpsEvent](../FormLang/XpsEvent.form) and
  [XpsReply](../FormLang/XpsReply.form) to the actual descriptor and buffer.
  Under the fresh exclusive counter contract, prove that read readiness
  goes `0 → 1 → 0`. Exit 0 requires a full write, drain, close and exactly
  eight little-endian output bytes. Account for
  descriptor reuse, interrupted calls and exit 1 separately. A short final
  output write can expose a prefix. Failure does not imply rollback.
* For Form Kernel, refine [evCreate, eventIO, eventReady and eventClose](../scripts/kernel/Event.form)
  and [pollArray](../scripts/kernel/Poll.form), including descriptor lifetime,
  user-buffer checks and the single-CPU assumption. For Linux, state the
  syscall contract and test it. A Form Kernel proof is not a Linux proof.
* Bind the input and reply to their observed byte order and normalization.
  [Linux conversion](../scripts/xps/native.py) replaces types and clears
  runtime bits. No proof can recover discarded EFI attributes from those
  rows alone. Keep physical ranges and replies local, guests on public data.

### Returning EFI application

* [Probe.form](../scripts/xps/Probe.form): prove the use of the relocated
  reply pointer, private buffers, entry/return and the two service calls against
  the [UEFI 2.11 layout](../scripts/xps/Layout.form). Require the loader to
  install the expected code, data, zero fill and stack. Require readable
  tables, authentic service targets and correct service writes. Assume calls
  return for a termination claim. A stalled service is not an error status.
* Prove `tableValid` checks both prefixes, bounds each header at 4,096
  bytes, and computes the CRC with bytes 16 through 19 treated as zero
  without modifying the table. CRC agreement cannot authenticate a pointer.
* Prove `inspect` returns the right status on bad tables, missing console,
  failed map call, invalid map and console failure. At most one map call,
  no retry, no boot-services exit. A valid empty selection reports zero,
  unlike the relay. Prove the CPU signature path, decimal conversion,
  separators, CRLF and terminator fit 128 UTF-16 code units. Match the
  [fixture's call order and output](../scripts/xps/fixture.c).

## Where the software proof stops

| Boundary | Useful work without changing the XPS | What remains external |
| --- | --- | --- |
| Proof and build | Bind the exact declaration, inputs, code, layout and direct targets. Replay independently and check changed witnesses fail. | [Checker and frontend assumptions](FORM-KERNEL.md#trust-boundary), fidelity of the ISA transcription and the actual loader. Identical links can share an error. |
| CPU and memory | Connect fetches and data accesses to permissions, page walks, TLB updates and failure behavior in the [machine model](INTEL-SDM-COVERAGE.md#model-boundaries). | CPUID and synthetic page tables do not establish live mappings, exception delivery or silicon conformance. |
| Interrupts and concurrency | Specify what can change across each call. Prove preservation under allowed interruptions or keep an explicit no-interference premise. | No observation of one successful run establishes all schedules, hidden firmware activity or timer progress. |
| Firmware compatibility | Repeat the public fixtures and disposable OVMF tests. Review the exact returning image and recovery plan before considering a real test. | A real return needs a present operator, separate permission and a recoverable machine. Stop if it requires weakening protections or changing persistent boot policy. A return is not firmware authentication. |

## Separate decision: physical SERVICE

The [paired guest](SERVICE-PLATFORM.md#standalone-boundary) expects Multiboot,
host admission and a QEMU completion signal. It is not the EFI probe or the
Form Kernel relay backend. The [checker](../scripts/check-service-platform.py)
sets `ready: false` unconditionally. These are design and evidence obligations,
not eight tests one can turn green by adjusting the host.

**December 18, 2026 recheck:** all 21 source pins matched and the offline
self-test passed. The [read-only inventory](SERVICE-PLATFORM.md#collect-reference-evidence)
refused the current environment on one setting: CPU 0 energy preference
was `performance` rather than `balance_power`. This affects comparability
with the reference run. It is not a ninth blocker or a scanner failure.
No setting was changed.

| Blocker | What can be done in software | Required beyond that model |
| --- | --- | --- |
| `one_cpu` | Specify one active execution context or prove interleavings, visibility and progress for a new concurrent profile. | Account for every sibling and core across boot, wake and reset. CPU affinity or a one-vCPU guest is insufficient. |
| `boot_trust` | Prove loader handoff, RAM ownership, continuous fetch, mode transitions and fault paths from explicit entry conditions. | Authenticate firmware, loader and exact staged image and justify the supplied entry state and RAM map. |
| `dma` | Extend [group and read/write proofs](../scripts/xps/Isolation.form) through grant, revocation, draining and reuse, including aliases and stale translations. | Show every master is absent or confined for reads **and** writes from boot through reset. The 28 functions in 21 Linux groups are inventory, not permissions. |
| `interrupts` | Compose trap entry, nesting, faults, charging and return. Check loss of fairness and [conditional timer progress](SERVICE-PROOFS.md#machine-assumptions). | Justify routing, delivery bounds, NMI, SMI and intervention by firmware. An observation count is not a deadline. |
| `device_ownership` | Specify authenticated requests, exclusive ownership, bounded completion, timeouts and failed transfers. | Replace emulator-only exit with a reviewed physical protocol and demonstrate actual ownership and delivery. |
| `resets` | Model a crash at every reservation, reply, scrub and reuse boundary. Prove no duplicate debit, stale acceptance or reuse before cleanup. | Validate persistence, anti-rollback, power loss and removal of residual or in-flight data on a dedicated test system. |
| `timing_speculation` | Define [permitted disclosures](SERVICE-PROOFS.md#observer-policy) first. Compare traces including failures, completion, contention, caches and speculative effects. | Justify the observer and hardware assumptions independently. Samples cannot prove absence of leakage or worst-case cycles. |
| `review` | Freeze target, artifact, allowed environments, competitors, metrics, assumptions, failures and reproducible evidence. | Independent review against [release criteria](RUNTIME-RELEASE.md#review-obligations), including attempted accesses, boundary costs, optimality and zero-cost safety. No physical CPU release spec is approved. |

Only pursue this track if the product needs to replace the trusted host.
Choose the observer and recovery policy first. Resolve boot, CPU, memory,
interrupt and device ownership before any dedicated lab validation. Do not
change this laptop's settings, assign devices or test power failure to close
these rows. If vendor evidence or independent review is unavailable, leave
the corresponding claim open.

## Linked code inventory

Measured on December 18, 2026. The December 19, 2026 links reproduced
the [recorded image, text and relay hashes](XPS-UEFI.md#evidence-on-the-reference-laptop).
Ranges are hexadecimal, end excluded. The 21-byte clip adapter belongs to
both the native scanner slice and the 330 reference bytes with independent
[conditional models](XPS-UEFI.md#independent-checks-and-controls).

| Shared text, image-relative | Bytes | Contract |
| --- | ---: | --- |
| `1000..1042` | 66 | Entry, read-map and console adapters, reference |
| `1042..106e` | 44 | Three pointers and CPU signature |
| `106e..12d8` | 618 | Decimal conversion and report |
| `12d8..1551` | 633 | Header and CRC |
| `1551..174b` | 506 | Inspect and status paths |
| `174c..1761` | 21 | Clip adapter, native proof and reference |
| `1761..1808` | 167 | Overlap loop, native proof |
| `1808..1b79` | 881 | Main scan, native proof including 13 branches to `1b70` |
| `1b80..1c73` | 243 | Selector, reference |

The direct calls are `1750 → 1b80` (selector), `1a2a → 1761` (overlap)
and `1a85 → 174c` (clip). The nine header branches to `1b70` start at
`1831 1845 1859 186d 188d 18a1 18e2 1910 1935`. The four row branches
start at `19a3 19d5 1a01 1a47`. These addresses are for inspection.
The proofs use offsets from `174c` and the encoded displacements.

The three gaps through `1c80` are 1, 7 and 13 bytes of padding. Total:
3,200 shared bytes. The relay adds 1,171 bytes in a separate `.text`:
entry and bridges (28), `receive` (146), `ready` (151), `roundTrip` (529)
and `relay` (317). Recompute after any change of toolchain or layout.

To inspect without running either candidate, use the [build prerequisites](XPS-UEFI.md#reproduce)
in a trusted checkout. This builds proof dependencies and links in temporary
storage. No firmware, guest, private snapshot or device access is needed.

```sh
export PATH="$HOME/.elan/bin:$PATH"
PYTHONPATH=scripts/xps python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import check
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    image, text, refs = check.build(d)
    relay = check.link_relay(d, text)
    for data in (image, text, relay.read_bytes()):
        print(len(data), check.digest(data))
    print('Independent references:', refs)
    for obj in ('twin.so', 'relay'):
        print(check.run(d, 'nm', '-n', '--defined-only', obj).decode())
    print(check.run(d, 'size', '-A', 'Probe.o', 'Map.o', 'page.o', 'Handoff.o').decode())
    code = check.run(d, 'objdump', '-d', '-j', '.formcode', 'twin.so').decode()
    print(*[line for line in code.splitlines() if '1b70 <' in line], sep='\n')
PY
```
