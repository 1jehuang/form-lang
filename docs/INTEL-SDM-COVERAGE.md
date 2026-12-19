# Intel SDM coverage and hardware models

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

Lean checks consequences of a transcription, **not** Intel conformance or
silicon behavior. Independent review of the packed-add transcription is
pending. Record the document digests, theorem names, scope and reviewed
revision before broadening the claim. The [two AVX2 component approvals](LEVENSHTEIN-RELEASE.md)
are conditional on their instruction models, not certification of silicon,
a whole execution platform or hardware timing. See the [release rules](RUNTIME-RELEASE.md).

## Machine targets

Prefer formalizing the local Dell XPS 14 DA14260 (Intel Core Ultra X9 388H).
Local `lscpu` and glibc loader diagnostics agree on CPUID family 6, model
204 (0xCC), stepping 2. Alternatively, target a specific AWS EC2 bare-metal
host already in use, not AWS in general. Neither requires a purchase.
For either, record the exact CPU features, microcode, firmware and devices
and tie assumptions to versioned specifications. RV64 compiler portability
is a separate goal.

## Check the transcription

Use the December 2024 Intel 64 and IA-32 Architectures Software Developer's
Manual. Save [Volume 1, 253665-086US](https://cdrdv2-public.intel.com/843827/253665-sdm-vol-1-dec-24.pdf)
as `intel-v1-dec24.pdf` and [Volume 2, 325383-086US](https://cdrdv2-public.intel.com/843829/325383-sdm-vol-2abcd-dec-24.pdf)
as `intel-v2-dec24.pdf`. From the repository root with the
[pinned Lean toolchain](LEAN-REFERENCE.md#building-and-checking-proofs), set
`PDF_DIR` to their directory and run:

```sh
root=$PWD
(cd "$PDF_DIR" && sha256sum -c "$root/config/intel-sdm/volume1.sha256" "$root/config/intel-sdm/volume2.sha256")
lake build FormLang.Hardware.IntelSDM.PackedAdd FormLang.Hardware.PackedExecution
```

Compare Vol. 1 §§9.3, 11.4.2 and Table 14-18 with Vol. 2B pp. 4-207 to
4-214. [PackedAdd](../FormLang/Hardware/IntelSDM/PackedAdd.lean) specifies
independent quadword sums modulo `2^64`. `legacy_exact`, `avx128_exact` and
`avx2_exact` cover active destination lanes for arbitrary decoded register
operands, including aliases. `bytes_exact` proves both directions for the
whole low-256-bit projection of 16 registers, preserving non-destinations,
for **only** these enabled instructions under normal completion:

| Bytes | Instruction | Effect on bits 255:128 |
|---|---|---|
| `66 0f d4 c1` | SSE2 PADDQ xmm0,xmm1 | Preserve, legacy destination is also an input |
| `c5 f1 d4 c2` | AVX VPADDQ xmm0,xmm1,xmm2 | Clear |
| `c5 f5 d4 c2` | AVX2 VPADDQ ymm0,ymm1,ymm2 | Compute two more sums |

Both VEX forms require AVX, OSXSAVE and XMM/YMM state. Feature flags
are inputs. [PackedExecution.all_encodings](../FormLang/Hardware/PackedExecution.lean)
separately checks execution or feature refusal for generated legacy no-REX
and two-byte VEX register forms. Unsupported bytes do not imply illegal
hardware instructions. Neither proof covers memory operands, higher ZMM
bits, general fetch, fault priority or timing. For VEX logic, the intermediate
store and SysV return, see the [AVX2 review](LEVENSHTEIN-RELEASE.md#technical-review).

## XPS 388H

On the Dell XPS 14 DA14260 with Intel Core Ultra X9 388H (SKU 245526),
run `python3 scripts/check-xps388h.py` unprivileged on Linux. It checks
DMI, online CPUs 0 to 15, required flags and sysfs cache reports against
[Xps388H](../FormLang/Hardware/Xps388H.lean). Revalidate if topology,
numbering or virtualization changes. An omitted cache or flag is unknown.

The [returning XPS UEFI probe](XPS-UEFI.md) shares its scanner with a
Linux test double and an OS event relay. Native Form and independent Lean
checks cover the normalized Linux result and the observed relay reply.
Only public fixtures go to Form Kernel guests. The hardware harness checks
CPU and PCI reports, not the active page tables or physical DMA enforcement.

`footprint_exact` counts distinct 64-byte line numbers touched by a byte
interval. `footprint64` accepts empty intervals and rejects wraparound.
It does not establish program accesses, resolve aliases across address
spaces or count misses, fills or transactions. `lake build FormLang.Experiments.XpsSumFootprint`
checks `linked_lines` for the recognized SSE2 pair-sum symbol, including
unaligned odd tails, under its sequential input-load interpretation.
Residency and cycles remain open. [no_inventory_ranking](../FormLang/Hardware/TimingBoundary.lean)
permits opposite time orderings for any two distinct binaries.

The native [XpsBounds.form](../FormLang/XpsBounds.form) fixes one XPS CPU
and models just two binary identities. `forward_rank` and `reverse_rank`
swap zero and one cycle. These are counterexamples to ranking by inventory,
not observed or necessarily realizable timings. In both models,
`faster_of_bounds` proves strict cycle order only given an upper bound for
one binary strictly below a lower bound for the other, valid in every
allowed world. Measurements on the XPS or a specific EC2 bare-metal host
are observations, not guarantees of those bounds.

[XpsTiming.form](../FormLang/XpsTiming.form) contains the automatic port of
both original `TimingBoundary` proofs with explicit typed dependencies.
Run `./form --check FormLang/XpsTiming.form` without Lean, or
[regenerate and compare the sources](LEAN-REFERENCE.md#port-a-theorem-inventory)
against the compiled Lean declarations.

## Model boundaries

Use `lake build` for the main library. Choose a model by observation, not
by its processor name:

* [MemoryAccess](../FormLang/Hardware/MemoryAccess.lean) resolves each byte
  with fixed permissions and reports the first failure. `PagedRam.resolve_ok_iff_xlate`
  connects this to a frozen walk below `KBASE` with a TLB miss at every byte,
  not evolving translations, concurrent atomicity or exception delivery.
* [X86](../FormLang/X86.lean) models word memory, four-level paging, large
  pages, PCIDs, targeted invalidation and accessed/dirty updates separate
  from software writes. Page-table writes do not refresh cached translations.
  The kernel direct map bypasses walks. XD and SMEP are permission predicates,
  not fetched instructions. A failed walk is not a modeled exception handler.
  See [isolation assumptions](THEOREM.md#x86-models).
* [irq_bytes_roundtrip](../FormLang/Backend/X64Trap.lean) covers a modeled
  interrupt envelope with a total `KBody`, not the boot stub. The
  [trap link](../FormLang/Architecture/X86TrapRefine.lean) relates CPL to
  `cs`, not all state. XSAVE round trips assume layout laws. `Sys.X86Spec`
  models v1, v2 and MDS with explicit barrier effects (`MD_CLEAR` required
  for buffer clearing), not cycles.
* Port/MMIO, CPUID, XGETBV and random instructions depend on supplied device
  or oracle contracts. `Dma.isolated` assumes confined translations.
  Single-CPU publication tests and [paired SERVICE](SERVICE-PLATFORM.md)
  do not prove real controller, IOMMU, timer or wire behavior.

Build the FIFO store buffer and locked compare-exchange experiments
separately. Ticket-lock progress assumes fair scheduling of steps and
flushes. One-word writeback needs drained buffers at shootdown acknowledgment.
Neither is a general result about mixed-size concurrent byte accesses:

```sh
lake build FormLang.Experiments.StoreBufferLitmus FormLang.Experiments.X86Locked \
  FormLang.Experiments.TsoTicket FormLang.Experiments.TsoWriteback
```
