# How far to verify the XPS

**Prove the shared scanner first. Then prove the OS reply under explicit
machine and I/O assumptions.** That covers the path the XPS actually ran,
without rebooting it. A real firmware run would answer a different
question: did this particular image run and return on this particular Dell?
It would not prove the scanner correct or make a physical service safe.

| Goal | What we have | What would finish that goal |
| --- | --- | --- |
| Check one observed Linux reply | [Done for the recorded snapshot](XPS-UEFI.md#evidence-on-the-reference-laptop). Form checked all 64 bits and Lean replayed the receipt. | Stop here for this question. The 430,991 pages count a normalized input, not available RAM. |
| Trust the scanner on **every** supported input, including rejection | Proved selector, guarded fold and arithmetic bounds. Tested linked code. | [Prove the two linked loops](#first-proof-the-shared-scanner) and their calls, memory accesses and exits. |
| Trust either application end to end under contracts | Tested the OS relay on Linux and Form Kernel. Tested the EFI application with doubles and OVMF. | [Prove the chosen caller](#two-callers-two-contracts). Do not make the other caller a prerequisite. |
| Observe a real Dell firmware return | Not observed. | Optional, separately authorized, attended test of the returning probe only. |
| Run an isolated physical service | **Blocked.** This is a different program and trust boundary. | [All eight platform obligations](#separate-decision-physical-service), including independent release review. Do not boot the guest image on the laptop. |

## First proof: the shared scanner

[Map.form](../scripts/xps/Map.form) contributes two loops totaling
[1,048 linked bytes](#linked-code-inventory), excluding the clip adapter.
Today [pageScan](../FormLang/XpsPage.form) starts with a **guarded history**.
The missing proof must start with bytes and registers instead. Assuming
that the guards have already passed would skip the very code in question.

**Target contract, not a current theorem.** For the pinned code and every
permitted entry state, execution terminates, restores the caller's stack
and saved registers, and writes only private stack space. Each attempted
fetch, load and store is permitted at that step. Invalid input returns all
ones, a valid selection with no eligible pages returns zero, otherwise the
result is `count * 2^32 + least_page`. Select type 7 with the runtime bit
clear and clip to `[1 MiB, 4 GiB)`. Count distinct 4 KiB pages, not the
length of a contiguous allocation. Never follow a described address.

Start with a legal x86-64 call, stable executable bytes and translations,
and sufficient disjoint stack. Require a stable, readable, initialized map
span **when the header permits descriptor reads**. Exclude asynchronous
interference initially. A well-shaped pointer to unmapped memory is not a
malformed descriptor. Its fault behavior needs a different contract.

Work in native `.form` against the linked instructions. Reuse the following
results rather than recoding the selector or proving another reference scan:

1. **`overlaps` first (167 bytes).** For a validated prefix of `i` rows,
   maintain `ptr = base + j * stride`, `j ≤ i`, and separation from the
   first `j` rows. Decrease `i - j`. Return 0 exactly for
   [XClear](../FormLang/XpsFold.form). For return 1, prove that a conflicting
   earlier row exists. Adjacency is legal. Ignored and runtime rows still count
   for conflicts. Prove both returns, including `i = 0` with no row load.
2. **`mapSummary` entry (881 bytes for the whole function).** Its nine early
   rejection branches check version, non-null base, nonzero size, 64 KiB
   limit, wrap, minimum stride, alignment, exact division and the 1,024-row
   limit. Prove the divisions are defined when
   reached. Derive [XBuffer](../FormLang/XpsBuffer.form) on success. No
   descriptor load on header refusal.
3. **Row loop.** Maintain `off = i * stride` and a matching
   [XTrace](../FormLang/XpsTrace.form) for the processed prefix. Justify the
   actual 4/8/8/8-byte reads at offsets 0/8/24/32, including repeated reads
   in `overlaps`. Four more rejection branches cover unaligned physical
   start, zero pages, end beyond `2^52` **pages**, and overlap. Equality at
   that end is legal. Discard a partial total on any failure.
4. **Calls and return.** Connect `clip` and `form_page` to `pageEngine`,
   prove all four `XUpdate` cases and decrease `rows - i`. Preserve the
   prefix across calls. Prove actual shifts, packing and both returns,
   not just existence of a compatible successful trace.

**Acceptance:** derive the result from the final linked bytes for every
allowed state, exhibit reachable examples for success, empty and refusal,
and independently replay the proofs. Require a changed comparison, load
offset, call target or failure value to be rejected by the relevant check
on a private copy. Never execute mutations. Keep the existing
[native controls](../scripts/xps/native.py) as regression tests, not proof.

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
| `review` | Freeze target, artifact, allowed environments, competitors, metrics, assumptions, failures and reproducible evidence. | Independent review against [release criteria](RUNTIME-RELEASE.md#review-obligations), including attempted accesses, boundary costs, optimality and zero-cost safety. No physical profile is approved. |

Only pursue this track if the product needs to replace the trusted host.
Choose the observer and recovery policy first. Resolve boot, CPU, memory,
interrupt and device ownership before any dedicated lab validation. Do not
change this laptop's settings, assign devices or test power failure to close
these rows. If vendor evidence or independent review is unavailable, leave
the corresponding claim open.

## Linked code inventory

Measured on December 18, 2026 for the [recorded hashes](XPS-UEFI.md#evidence-on-the-reference-laptop).
Ranges are hexadecimal, end excluded. These are places to attach proofs,
not a percentage of correctness. The 330 reference bytes have independent
[conditional models](XPS-UEFI.md#independent-checks-and-controls).

| Shared text, image-relative | Bytes | Contract |
| --- | ---: | --- |
| `1000..1042` | 66 | Entry, read-map and console adapters, reference |
| `1042..106e` | 44 | Three pointers and CPU signature |
| `106e..12d8` | 618 | Decimal conversion and report |
| `12d8..1551` | 633 | Header and CRC |
| `1551..174b` | 506 | Inspect and status paths |
| `174c..1761` | 21 | Clip adapter, reference |
| `1761..1808` | 167 | Overlap loop |
| `1808..1b79` | 881 | Main scan, 13 branches to `1b70` |
| `1b80..1c73` | 243 | Selector, reference |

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
