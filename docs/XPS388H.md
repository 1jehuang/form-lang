# Dell XPS 14 DA14260 / Intel Core Ultra X9 388H

`FormLang.Hardware.Xps388H` is a host-specific target description, not an emulator or a registered release task. `python3 scripts/check-xps388h.py` compares the actual Lean definitions to this Linux host. It reads DMI model, per-CPU flags and sysfs cache leaves without requesting privileges. A different CPU numbering, VM, offline CPU or changed report requires revalidation. A match is evidence about what Linux reports, not a proof of firmware or silicon correctness.

Intel's Core Ultra X9 388H product specification (SKU 245526) documents AVX2. The Intel 64 and IA-32 Software Developer’s Manual, Vol. 2, PADDQ/VPADDQ, specifies the packed lane interpretation. The model covers 128-bit SSE2 and 256-bit AVX2 forms; it does not interpret arbitrary machine bytes. Cache capacities, line widths and sharing masks come from this host, not an ISA promise. Absent sysfs levels are unspecified. Other instruction behavior, register files, page walks, and concurrency are not integrated here yet. Do not infer unsupported features from omissions.

The aligned footprint theorem counts *addresses*, not cache fills. Worlds leave L1 residency and cycles open. Timing numbers are arbitrary placeholders, not measured bounds; all-world proofs cannot select a preferred timing table. For a release, independently fix the task, machine semantics, allowed competitors, boundary costs and resource metrics; supply a proof for the exact artifact. The target description alone grants no approval.

## Completed scope: contiguous architectural cache-line footprint

Reference: a line is touched iff at least one byte address of the requested interval lies in it (`touches`). `footprint_exact` proves equivalence in both directions with the computed interval of line numbers, for every start, size and line, not just aligned samples. `footprint64` rejects address wrap and accepts empty intervals. Its result is the number of distinct line numbers in the given address space, not cache transactions, cache misses, or physical-line identity across virtual aliases. It does not assert a routine actually accesses those bytes; that requires a separate execution/trace proof.

| Scope item | Treatment |
|---|---|
| Line width on this host | Live cache reports checked across all online CPUs; 64 bytes is the model parameter fixed for this target. |
| Byte addresses, empty range, alignment, last byte and overflow | Included. All offsets and sizes covered by `footprint_exact`; 64-bit query checks the end before returning. |
| Cache contents, eviction, hardware prefetch and timing | Not inputs to the mathematical line-address set. No hit, fill or cycle conclusion. |
| Page translation and virtual aliases | No address-space conversion; do not interpret a virtual footprint as a physical one. |
| General program execution and system peripherals | Outside scope; no inference of correctness, termination, or optimality for binaries. |

`lake build FormLang.Experiments.XpsSumFootprint` checks `linked_lines`: for the complete recognized SSE2 pair-sum symbol, every valid nonwrapping slice has the specified wrapping sum and exactly the input-line set computed by the target model. The proof walks individual 8/16-byte load events including the odd tail. The existing whole-symbol recognizer and sequential cursor interpretation remain trust boundaries; this is not a general x86 instruction decoder or a hardware release certificate.

For the architecture-wide inventory, supported scopes and remaining gaps, see `docs/HARDWARE-MODELS.md`.
