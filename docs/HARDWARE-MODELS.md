# Hardware models: scope and implementation map

Start a proof by selecting the observations it needs. Modules in this table
are not interchangeable, nor are they collectively a complete CPU emulator.
The first supported path here is ordinary x86-64 user-mode integer/SIMD code
on the inventoried XPS. Kernel, RV64 and concurrency fragments have separate
assumptions. Never import a conclusion about one machine as a fact about another.

| Layer | Implemented | Boundary / next missing link |
|---|---|---|
| Instruction bytes and feature availability | `PackedExecution.all_encodings`: register operands for legacy no-REX and two-byte VEX packed qword add, including AVX vs AVX2 and OS-state admission | No general fetch/decode, CPUID execution or exception-priority model. Unrecognized is not illegal. |
| Integer registers, arithmetic, flags and branches | `Hardware/RegisterFile` models GPR aliases including high-byte writes; `IntegerControl` models 64-bit ADD and five branch conditions | Not all instructions, flags, or actual branch encodings. |
| Vector and numeric semantics | `RegisterFile`: wrapping qword lane addition and legacy versus VEX upper-half effects; `X86Leaf.avx2_result` connects one real encoding to all four result lanes and other-register preservation | `Binary64` also classifies all binary64 bit patterns, gives finite dyadics and sign-mask semantics. Floating-point rounding, exceptions, MXCSR, wider/masked vectors and x87 need their own contracts. |
| Ordinary memory and faults | `Hardware/MemoryAccess`: each byte translated/permission checked, little-endian access, first failing byte, frame theorem. Device access is distinct from ordinary RAM. | Fixed translation during the operation. No concurrent atomicity claim, architectural fault priority, or exact Intel fault codes. |
| Translation, protection and privilege | `X86.lean` models selected page walks, large pages, PCIDs and invalidations; `Sys/Trap` has a separate trap model | `PagedRam.resolve_ok_iff_xlate` connects the frozen walker to every byte below KBASE on TLB misses. TLB-hit/state evolution remains open. No complete x86 privilege, interrupt or context-switch semantics. |
| Function and environment boundaries | `Hardware/SysVLeaf` and `X86Leaf.return_ok` connect an eight-byte stack read to integer result, callee-saved GPRs, RIP, RSP and DF | Not a whole routine verifier; canonical executable target and no CET are preconditions. No signal delivery, unwind or kernel ABI. |
| Shared memory and synchronization | `Experiments/X86Tso` and `StoreBufferLitmus`: FIFO, forwarding and fence cases on abstract words; `X86Locked` adds drained-buffer atomic compare-exchange | Not integrated with ordinary byte access; no general atomics, mixed-size access or cache-coherence refinement. |
| Caches, topology and speculation | `Hardware/Xps388H`, `X86Plru`, `TenancySpec*`: observed geometry, line-address footprints and separate policy/security models | Address footprint is not residency, physical traffic or time. No complete predictor, prefetcher or interconnect model. |
| Devices and asynchronous events | `Sys/Mmio` and `Sys/Drivers`: timer and UART traces and explicit device contracts | Not an XPS device implementation. `Dma.isolated` proves frame preservation given confined requester translations. `DeviceBoundary` covers latched interrupt delivery and a conditional write-back/flush crash contract. Neither establishes an actual controller configuration, disk guarantee or GPU semantics. |
| Cost and time | `Runtime`, `Hardware/Xps388H`, `pilot/x86/timing`: separate architectural counts, unconstrained timing, and measurements | `TimingBoundary.no_inventory_ranking` proves that inventory alone cannot rank distinct binaries. No physical cycle policy, frequency guarantee or release approval. Energy and power are not modeled. |

## Validation and evidence

Run `lake build`, `lake build FormLang.Experiments.StoreBufferLitmus FormLang.Experiments.X86Locked FormLang.Experiments.XpsSumFootprint`, and on the named host `python3 scripts/check-xps388h.py`. `Hardware/X86Leaf` is built on the normal path; the experiments stay isolated. Executable examples in the modules cover unavailable vector state, unrecognized bytes, carry and signed overflow. Register and memory results quantify over arbitrary incoming state rather than only those examples.

Architectural references: Intel 64 and IA-32 Architectures Software Developer’s Manual, Vol. 1 §3.4.1.1 (GPRs), Vol. 2 entries ADD, Jcc, PADDQ/VPADDQ, CPUID and XGETBV; System V AMD64 ABI 1.0 §§3.2.1–3.2.3. Host observations and scope are in `XPS388H.md`. Checking these Lean models does not prove that a chip implements the cited specifications.
