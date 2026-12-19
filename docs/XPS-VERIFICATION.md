# How far to verify the XPS

**Both applications are proved to their software-visible endpoints in a
restricted x86-64 model.** The relay ends at Linux-like `exit` (syscall 60)
with a specified stdout observation. The EFI probe ends at return to its
caller, including any `OutputString` request and status. They share a
scanner. Neither invokes the other or transports a map to the other.

Open the [interactive architecture diagram](XPS-ARCHITECTURE.html) locally
to compare the two paths for a nonempty selection, no matches or overlapping
ranges. Choose **Proof boundary** to see what the model assumes.

| Question | Evidence | Limit |
| --- | --- | --- |
| What does this installed code do? | Native Form proofs for [the scanner and selector](#first-proof-the-shared-scanner) and [both entries](#two-callers-two-contracts), checked against fresh linked bytes. | The [architectural contract](#where-the-software-proof-stops) is the stopping point. |
| Did a particular reply match a particular map? | [Recorded Linux receipt](XPS-UEFI.md#evidence-on-the-reference-laptop) for all 64 bits. | 430,991 eligible pages on normalized input, not a free RAM measurement. |
| Does the code run with actual interfaces? | Linux, a native EFI test double, Form Kernel and disposable OVMF [observations](XPS-UEFI.md#reproduce). | Only the tested inputs and environments. No Dell firmware boot or silicon claim. |
| Can the laptop run a physical isolated service? | **Not established.** | A different program with [eight separate blockers](#separate-decision-physical-service). |

The [gate](../scripts/xps/check.py) requires strict architecture-2
profiles for the firmware and relay procedures. Their independent plans
check source branches, loops and effects. This is distinct from proving
the built programs. [scan.py](../scripts/xps/scan.py) and
[clients.py](../scripts/xps/clients.py) extract independent decimal octets
from the actual links. Form checks both the byte equations and the effects
of the named instruction sequences. A hash match, a disassembly, a
successful emulation or an architecture profile alone cannot establish
those effects. The [inventory](#linked-code-inventory) accounts for code
and padding separately.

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
* The **243-byte selector** follows a seven-byte alignment gap.
  [XpsLeaf](../FormLang/XpsLeaf.form) pairs the closed instruction
  vocabulary with register effects, including the subtract/CMOVB sequence,
  the 25-byte skip, both return registers and the restore path.
  [`xlEquivalent` and `xlNative`](../FormLang/XpsLeafBound.form) discharge
  the live LEA bounds and relate the native runs in both directions to
  `XReaches @image d` on the arguments proved by the scanner. `pageEngine`
  comes from the [real selector](../FormLang/XpsPage.form). The gate also
  regenerates the full 984-byte ELF object and compares it byte for byte.
* [`xcScanner`](../FormLang/XpsChain.form) binds the selector and scanner
  literals in one root. [`xaCallMap`](../FormLang/XpsScanCall.form) provides
  `XAScanner d (xaMap d (XReaches @image d))` for both callers. The memory
  at the call is used for every field and is unchanged at the continuation.
  The separate cases root below checks four particular returns in addition
  to the universal scanner contract.

### Reproduce the scanner receipt without booting

Use the [build prerequisites](XPS-UEFI.md#reproduce) in a trusted checkout.
Despite its name, this mode checks both callers too. It does not run the
images, start a guest, read firmware or collect a host map.

```sh
sha256sum -c bootstrap/form.sha256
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

**December 19, 2026, fresh scanner-only run:** both architecture-2
profiles and all eight native receipt jobs passed. The [portable rerun](XPS-UEFI.md#portable-verification-on-december-19-2026)
matched them. These counts include imports and overlap, so do not add
the rows. The checker SHA-256 at `c14c84e7` was
`8ee14df0cfb05dfef1e1a2232416866dedeba1465e16384dc12545fa0530b3c8`.

| Receipt | Actions | Declarations | Theorems |
| --- | ---: | ---: | ---: |
| Scanner and exact cases | 311,779 | 1,561 | 642 |
| Scanner + selector + caller port | 388,683 | 1,909 | 647 |
| OS entry + installed layout | 415,727 | 1,792 | 626 |
| EFI entry + banner | 444,339 | 2,067 | 700 |
| Machine operations + PE setup | 415,748 | 1,825 | 718 |
| Decimal seed | 340,643 | 1,490 | 539 |
| RIP sites and ranges | 440,880 | 1,689 | 633 |
| Frame homes and stack paths | 179,371 | 1,179 | 409 |

The gate accounted for all 3,200 shared bytes as instruction slices or
checked padding, plus 1,171 bytes of separate relay code. The
[gate controls](XPS-UEFI.md#independent-checks-and-controls) rejected
all 12 scanner, four selector and 16 caller byte mutations, as well as
targeted errors in layout, constants, status and witnesses.
The scanner-and-selector job retains the reflected selector through
`pageEngine`. It omits unrelated snapshot and reply imports. A separate
job builds the unabridged selector. [Proof sharing](../FormLang/XpsLive.form)
uses equality transport without relaxing the checker limits.

## Two callers, two contracts

[`XAOp`](../FormLang/XpsCaller.form) packages code bytes, PC constraints
and a continuation transformer. [The instruction families](../FormLang/XpsInstructions.form)
interpret the actual supported loads, stores, arithmetic, comparisons,
branches and calls. [ABI adapters](../FormLang/XpsAdapters.form) have
fixed byte strings and explicit argument, save/restore and return effects.
These effects are part of the model. They are not inferred by trusting an
external disassembler. Each `*Targets` proof checks relative control flow.
Each `*Flow` proof connects the instruction effects to the next cut or
return. Back edges require finite derivations. [`xrSeal`](../FormLang/XpsOsImage.form)
and [`xfSeal`](../FormLang/XpsEfiImage.form) hold independently of all
service choices, continuations and initial data.

The entry theorems are continuation proofs. The observer must accept each
specified terminal case. The proof constructs the execution leading to
that observer using the primitive operation rules, not a premise that the
application reached its intended output. The scanner, decimal seed and
machine facts are reusable proof interfaces. The gate checks providers
and consumers in separate roots where necessary rather than exceeding the
native proof-frame limit. It is not a single proof of the toolchain.

### OS reply

[`xrRelayTotal`](../FormLang/XpsOs.form) follows `_start` through
[the linked relay](../scripts/xps/Handoff.form) to syscall 60. The
[receive loop](../FormLang/XpsReceive.form) decreases the remaining byte
count on every positive partial read and preserves the exclusive end of
the buffer. [Framing](../FormLang/XpsFraming.form) reads eight bytes of
little-endian length, then the specified body, then probes for EOF with
a separate one-byte read. Only a complete frame reaches the tail jump to
`mapSummary(rows, length, 48, 1)`.

| Exit | Path under the service laws |
| ---: | --- |
| 2 | Short frame, input error, zero or oversized length, or nonzero EOF probe. No scan or reply. |
| 3 | Complete frame but invalid scan, including a nonintegral row count. No reply. |
| 4 | Valid scan with no eligible page. No reply. |
| 1 | Event creation, readiness, transfer, close or output failure. A short stdout write can expose a prefix. No rollback guarantee. |
| 0 | Nonempty result, successful counter transaction and close, exactly eight low-byte-first output bytes equal to the returned scan word. |

For a nonempty scan, [`xrWord`](../FormLang/XpsDelivery.form) connects the
summary to the packed word and its [event encoding](../FormLang/XpsEvent.form).
The program requests `eventfd2(0, 2048)`. [`xrReadyTotal`](../FormLang/XpsPoll.form)
checks both the poll return and `revents`. On a successful path these are
`0, 1, 0` around an eight-byte write and a draining eight-byte read. The
program clears the reply cell before reading, checks the reloaded value
and closes before stdout. [`xrTotal` and `xrCloseOnce`](../FormLang/XpsTransaction.form)
account for the cleanup path: once a descriptor is acquired there is one
close attempt, not a promise that a failed close released it.

This uses returning Linux-like calls, an input prefix matching memory,
valid stdin and stdout, a fresh exclusive ordinary counter (no semaphore,
other writer or descriptor reuse), and the specified transfer, poll,
close and observation rules. The model does not assume all calls succeed.
Blocking forever, asynchronous termination and violations of descriptor
ownership are outside the theorem. Running the ELF on Form Kernel also
tests that backend. It does not prove either kernel implements these laws.

### Returning EFI application

[`xpEfiTotal`](../FormLang/XpsEfi.form) starts with the handle, system
table and incoming RDI/RSI. It uses the system table, not the handle,
for [`inspect`](../FormLang/XpsInspect.form) and restores both saved
registers on return. `xpLink` supplies the actual validator and report
procedures. Its universally quantified continuation permits the caller to
use the entry proposition itself, with identity elimination. Neither local
procedure's correctness is a firmware assumption.

1. [`xfTableTotal`](../FormLang/XpsValidator.form) checks the system and
   boot-services headers in order. Checks include a non-null aligned
   pointer, the 24-byte prefix, signature, major revision 2, zero reserved
   field, required size (104 or 64), at most 4,096 bytes and no wrap.
   [`xfCrcTotal`](../FormLang/XpsCrc.form) folds the original bytes with
   offsets 16 through 19 treated as zero. It starts and finishes with the
   all-ones 32-bit mask and uses eight reflected bit steps per byte with
   polynomial `0xedb88320`. No firmware table is modified.
2. [Lookup](../FormLang/XpsLookup.form) reads the boot pointer at +96,
   `GetMemoryMap` at +56, console at +64 and `OutputString` at +8 from
   their respective bases. Bad tables or a null map function return
   `0x8000000000000002`. Missing console or output returns
   `0x8000000000000003`. These paths need no map call.
3. [Preparation](../FormLang/XpsPrepare.form) uses the relocated reply
   pointer `p`, writes capacity 65,536, stride zero and version zero and
   does not initialize the key slot. [`xpRequestTotal`](../FormLang/XpsGetMap.form)
   supplies the five arguments `p, buffer, p+8, p+16, p+24`. There is at
   most one map call. Any nonzero status, including a warning, is returned
   unchanged without interpreting the reply or attempting output.
4. On zero status, [`xpFinishTotal`](../FormLang/XpsMapReply.form) reads
   size, stride and version in the post-service memory. It invokes the
   same scanner as the relay. Invalid maps return `0x8000000000000021`.
   On valid input, [`xpResult`](../FormLang/XpsMapResult.form) derives
   the exact row quotient and high 32-bit page count. Empty selection is
   reportable with zero pages.
5. [`xmReportTotal`](../FormLang/XpsReport.form) copies the 36-character
   prefix `FORM UEFI v1 cpu rows stride pages: `, including its last space.
   The first field is zero if the highest basic CPUID leaf is zero,
   otherwise leaf 1 EAX. Rows, stride and eligible pages follow.
   [`xdSeed`](../FormLang/XpsSeed.form) establishes `10^19` as the first
   divisor. [`xdNumberTotal`](../FormLang/XpsDecimal.form) and
   [`xmFieldsTotal`](../FormLang/XpsFormat.form) establish unsigned decimal
   fields, single spaces and CR/LF/NUL. At most `36 + 4*20 + 3 + 3 = 122`
   UTF-16 code units are stored in 128 slots. The observation is the
   attempted string and returned status, not pixels. The caller forwards
   `OutputString`'s status unchanged.

Assume the conditional read windows of [`XFView`](../FormLang/XpsTables.form)
and `XPViews`, including the non-null console prefix, correct relocation,
private stores, authentic service targets and returning ABI-compliant
firmware. On map success the reply fields and admitted map reads must be
accessible, and the banner, message store and console capability preserved.
Success does **not** imply a well-formed map. CRC agreement is not
pointer authentication. No retry or `ExitBootServices` is modeled or needed.

## Where the software proof stops

### Installation and resources

* [`xwRefine`](../FormLang/XpsMachineOps.form) supplies the arithmetic
  port from [low-word addition and per-bit semantics](../FormLang/XpsWordOps.form),
  [saturating subtraction](../FormLang/XpsMinus.form) and logical shift.
  It derives no-carry and carry cases using Euclidean uniqueness, and
  identifies the weight for `SHR 32` as `2^32`. The CRC recurrence is
  parameterized by these machine AND, XOR and SHR operations, not a
  firmware checksum oracle. Binary constants use the witnessed doubling
  law `xTwice, xDouble`. A numeric bound does not imply page permissions.
* [`xlSeal`](../FormLang/XpsSites.form) binds seven PC/instruction pairs
  to `RIP + 7 + disp32`. Four are in the shared PE text and three in the
  relay. The first is a MOV through the relocation cell, not a LEA.
  The two long displacements include the third byte `0x01`. [`xlLinux`](../FormLang/XpsMapped.form)
  gives the internal word bounds at ELF entry `0x414000`, rows `0x415000`
  and 16-byte reply/poll area `0x421000` without a caller fit premise.
  [`xrLoaded`](../FormLang/XpsLoadedOs.form) uses them at `xrRelayTotal`.
* For any installed PE base with `base + 0x15000 < 2^64`,
  [`xlEfi`](../FormLang/XpsLayout.form) separates the pointer cell at RVA
  `0x2000`, reply at `0x2008`, map at `0x2028`, message at `0x12028`,
  banner at `0x13000` and relocation directory at `0x14000`. The
  [address equations](../FormLang/XpsAddresses.form) use an exact
  [256-byte radix](../FormLang/XpsPowers.form). [`xpInstall`](../FormLang/XpsInstall.form)
  packages these bounds and the primitive consequences in the same
  [`XPSetup`](../FormLang/XpsSetup.form) consumed by `xpEfiTotal`.
* [`xsSeal`](../FormLang/XpsFrames.form) checks ten prologues and
  maximum observed RBP offsets. The gate gathers all candidate aligned
  negative home displacements for the supported MOV forms from the
  corresponding sections. [`xsLinuxBytes` and `xsProbeBytes`](../FormLang/XpsStack.form)
  bound every path of the modeled call graph by **352 and 456 bytes**
  below the respective incoming RSP. The accounting includes return
  slots, saved registers, locals, alignment, shadow space and argument
  five. The relay scanner bridge jumps without pushing a second return
  address. The bounds stop at the syscall or firmware service boundary.
  They exclude firmware, kernel and asynchronous stack use.

### Environmental assumptions

The proof depends on the [native checker and frontend](FORM-KERNEL.md#trust-boundary),
correct artifact extraction, and the fidelity of the restricted instruction,
ABI and call-graph models. The instruction constructors, including fixed
multi-instruction adapters, are a transcription of the supported effects.
There is no theorem deriving a decoder from raw bytes or verifying the
compiler for arbitrary inputs. The Python gate checks one exact PE and
ELF layout, not a general loader. It checks installed-byte candidates,
section and load records, code permissions, direct targets, padding and
relocation metadata. A real loader must install them as specified and
supply the entry state, stack, permissions and relocated pointer.

Assume stable, coherent little-endian views at every required width,
nonaliasing owned buffers, legitimate CPUID, legal calls, returning
services and no unmodeled interference. The model does not implement
live page walks, fault delivery, interrupts, DMA, concurrent writers,
firmware internals, kernel refinements, speculation or timing. It does
not prove that the machine implements this architecture. Observations
below this boundary are useful tests, not premises establishing physical
conformance. No reboot or firmware modification is needed for these proofs.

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
| `review` | Freeze target, artifact, allowed environments, competitors, metrics, assumptions, failures and reproducible evidence. | Independent review against [release criteria](RUNTIME-RELEASE.md#review-obligations), including attempted accesses, boundary costs, optimality and zero-cost safety. No physical XPS platform or entire service is approved; the [AVX2 component specs](LEVENSHTEIN-RELEASE.md) do not change this. |

Only pursue this track if the product needs to replace the trusted host.
Choose the observer and recovery policy first. Resolve boot, CPU, memory,
interrupt and device ownership before any dedicated lab validation. Do not
change this laptop's settings, assign devices or test power failure to close
these rows. If vendor evidence or independent review is unavailable, leave
the corresponding claim open.

## Linked code inventory

Ranges are hexadecimal, end excluded. The gate checks the same 3,200
shared text bytes in the PE, the ELF twin and the relay. The 21-byte clip
adapter belongs to the scanner, not an additional 21 bytes.

| Shared text, image-relative | Bytes | Contract |
| --- | ---: | --- |
| `1000..1042` | 66 | EFI entry and two service adapters |
| `1042..106e` | 44 | Three pointers and CPU signature |
| `106e..12d8` | 618 | Decimal conversion and report |
| `12d8..1551` | 633 | Header and CRC |
| `1551..174b` | 506 | Inspect and status paths |
| `174c..1761` | 21 | Clip adapter and packed return |
| `1761..1808` | 167 | Overlap loop, native proof |
| `1808..1b79` | 881 | Main scan, native proof including 13 branches to `1b70` |
| `1b80..1c73` | 243 | Native selector and reflected Form result |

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
PYTHONPATH=scripts/xps python3 -B - <<'PY'
from pathlib import Path
from tempfile import TemporaryDirectory
import check
with TemporaryDirectory() as tmp:
    d = Path(tmp)
    image, text, refs, banner = check.build(d)
    relay = check.link_relay(d, text)
    for data in (image, text, relay.read_bytes()):
        print(len(data), check.digest(data))
    print('Reference spans:', refs, 'banner bytes:', len(banner))
    for obj in ('twin.so', 'relay'):
        print(check.run(d, 'nm', '-n', '--defined-only', obj).decode())
    print(check.run(d, 'size', '-A', 'Probe.o', 'Map.o', 'page.o', 'Handoff.o').decode())
    code = check.run(d, 'objdump', '-d', '-j', '.formcode', 'twin.so').decode()
    print(*[line for line in code.splitlines() if '1b70 <' in line], sep='\n')
PY
```
