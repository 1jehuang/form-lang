# Intel SDM conformance ledger

**Status: mechanically checked against a transcription; independent specification review pending.** This ledger concerns architecture documentation, not inspection of a laptop or silicon certification. It is not a registered release policy.

Reference: Intel 64 and IA-32 Architectures Software Developer’s Manual, Volume 1, December 2024, order 253665-086US. Obtain the PDF from `https://cdrdv2-public.intel.com/843827/253665-sdm-vol-1-dec-24.pdf`, save as `intel-v1-dec24.pdf`, then run `sha256sum -c /path/to/config/intel-sdm/volume1.sha256` in its directory. Build the proof with `lake build FormLang.Hardware.IntelSDM.PackedAdd`.

| Scope | Source and translation | Mechanically checked result |
|---|---|---|
| Active destination quadwords, legacy register-register 128-bit PADDQ | §11.4.2 describes packed quadword addition; §9.3 explains truncating wraparound. Transcription: add corresponding input lanes modulo 2^64. | `legacy_exact`: for arbitrary pre-state, register choices and proposed active destination, the reference accepts it iff it equals the implementation’s result. |
| Active destination quadwords, VEX.256 register-register VPADDQ | Table 14-18 identifies 256-bit promotion under AVX2. Apply the same arithmetic independently to four quadwords. | `avx2_exact`: the same iff for all four destination lanes, including aliased register choices. |

Assumptions: decoded legal register operands, enabled feature and OS state, normal completion. This scope does not specify decoding, faults, flags, upper bits outside the active destination, memory, instruction scheduling or timing. Other FormLang modules may address some of those subjects; this ledger does not certify them. Reviewers should check the opcode-specific operation and overflow clauses against the corresponding pinned Volume 2 entry before approving a broader instruction claim. Independent reviewers should record document digests, scope, theorem names and review revision; until then this remains a checked transcription, not independently approved conformance.

### Opcode-specific cross-check and complete vector projection

Volume 2, combined manual 325383-086US, December 2024, Vol. 2B pp. 4-207 through 4-214, packed integer add entry. The exact PDF is `https://cdrdv2-public.intel.com/843829/325383-sdm-vol-2abcd-dec-24.pdf`; verify with `config/intel-sdm/volume2.sha256` as above. The opcode table identifies the legacy 66/0F/D4 and VEX.256/66/0F/D4 forms. The description and operation confirm independent wrapping quadword sums, destructive legacy destination, preserved legacy upper bits, and distinct VEX sources. The exceptions section refers non-EVEX forms to Type 4 conditions: normal completion is a premise, not a conclusion that faults never happen.

`bytes_exact` connects byte admission, actual modeled execution and the reference relation in both directions. It covers exactly `66 0f d4 c1`, `c5 f5 d4 c2`, and `c5 f1 d4 c2`, with enabled features, over arbitrary prestates and proposed poststates of the entire 16-register **low-256-bit** vector projection. This includes every non-destination register. No claim is made for other encodings, exception priority, higher ZMM bits or elapsed time. Verification: `lake build FormLang.Hardware.IntelSDM.PackedAdd`. Axiom inspection finds only `propext` and `Quot.sound`. This source cross-check was performed by the implementer, not an independent sign-off.

The third encoding is VEX.128 VPADDQ xmm0,xmm1,xmm2 (Volume 2B, same entry). It requires AVX, not AVX2, with the modeled OS state enabled. Unlike legacy PADDQ, it clears bits 255:128 of the destination in this projection. `avx128_exact` covers arbitrary register operands after decoding; `bytes_exact` covers this concrete encoding including unchanged non-destination registers. Decoder controls check admission without AVX2 and rejection when YMM state is disabled.
