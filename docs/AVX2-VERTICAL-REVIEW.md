# AVX2 vertical leaf: technical review, 2026-12-15

**Recommendation: accept the scoped technical result for authority review.**
No unresolved discrepancy was found within the stated grammar. This is not
registration, a signature or an independent release-authority decision.
The live publisher must still refuse this key.

| Review input | Identity |
|---|---|
| Profile | `x86-64-sysv/levenshtein-vertical/avx2-v1` |
| Reviewed checkout | `ab692562b8c9e8459ca179626ea2a9ddedfd6874` |
| [Proposed entry file](../config/review/vertical-avx2-v1.json) SHA-256 | `2528f6dd33fb6dd20be6d1d4e91b629a9b7b44849dfd08da170830d287f9a89e` |
| Raw 17-byte function SHA-256 | `579f4eb22b28185e9dbd7cdb162f69c6b2f48a7e993885287f3dfa51f9c9f631` |
| [Lean policy and certificate](../FormLang/Levenshtein/VerticalCall.lean) | `FormLang.Levenshtein.VerticalCall.policy` and `.certificate` |
| Rebuilt Form host SHA-256 | `c31432fa1995930ecf87417dcc8f6d5b2090eadcd13b9922060ce5d1231495a9` |

Three fresh, read-only agent reviews examined the instruction semantics,
memory/ABI boundary and optimization argument separately at `9b8ba17`.
The reviewed Lean definitions and candidate did not change. The proposal
was clarified, not broadened. A fourth read-only review checked the host
change `42ee131` and its mixed-registry rehearsal. These checks are distinct
from approval by an authorized maintainer.

## Source checks

* [Intel SDM Volume 2, 325383-086US](INTEL-SDM-COVERAGE.md#opcode-specific-cross-check-and-complete-vector-projection),
  verified against [the PDF digest](../config/intel-sdm/volume2.sha256).
  Vol. 2A pp. 2-6 to 2-19 and 3-4 cover ModR/M, inverted VEX fields and
  WIG. Vol. 2B pp. 4-227–232, 4-409–411 and 4-528–530 specify the four
  logic operations. In particular VPANDN complements the `vvvv` source.
  Check VMOVDQU on pp. 4-72–79, POP on p. 4-397 and near RET on pp. 4-566–567.
  For feature and state premises see Vol. 2A pp. 2-29, 3-226 and 3-251
  and Vol. 2D p. 6-70.
* [AMD64 psABI 1.0, LP64 calling sequence](https://gitlab.com/x86-psABIs/x86-64-ABI/-/blob/e1ce098331da5dbd66e1ffc74162380bcc213236/x86-64-ABI/low-level-sys-info.tex),
  2025-03-12, §§3.2.1–3.2.3 and Fig. 3.4. The linked source file has
  SHA-256 `2d42f2ab76b99a3b8456e6bc07e18314e85991119f72db90ca1175328e27b705`.
  Three named `__m256` arguments occupy YMM0–2, the first pointer uses
  RDI, and the vector result uses YMM0. No stack-passed vector or varargs.

## What the checks distinguish

* **Hardware correspondence.** `view_exact` compares per-bit traces with
  execution, including the intermediate store and final RAM readback.
  Decoder, task, prices and world assumptions are shared. GNU objdump 2.47
  matched 8,192 C5 and 65,536 C4 logic forms, 16 stores and one RET. This
  checks instruction boundaries and operands, not silicon or every rejected
  x86 encoding. The model rejects a malformed suffix *before* entry. It
  makes no safety claim for executing an unchecked prefix.
* **Frame.** `RDI + 32 ≤ 2^47`, `RSP + 8 < 2^47` and return target `< 2^47`
  are mathematical bounds, even on wider machines. The last aligned stack
  slot below the limit fails the post-pop bound. Mapping does not grant live
  caller authority. Separate virtual spans can still alias physically, so
  `Frame.disjoint` is essential. A third virtual alias of an output byte can
  see it change. The frame protects other **physical** data bytes. The
  [Lean examples](../scripts/levenshtein/VerticalReview.lean) also check a
  backwards physical page join and a second-page permission denial.
* **Cost.** The independent six-row search tracked all 16 registers and
  whether the store result had ever been available. At depths 0, 1 and 2
  it found 1, 225 and 30,103 distinct states and no joint solution.
  `VerticalCall.lower` proves the bound for every functional competitor.
  Three gates plus the store and RET attain **5 instructions and 17 bytes**.
  A different 17-byte implementation reuses the stored register and ties.
  An 18-byte VEX3 equivalent is dominated. Neither matches the named proof.
  Safety uses the competitor itself at identical cost. Timing is unrestricted.
* **Native observations.** On an Intel Core Ultra X9 388H, 133,312 calls
  covered all 32 alignments. Another 70 checked 31 page splits and four
  page edges with AC clear and set. Snapshots checked GPRs, DF, return slot,
  MXCSR and x87 control. The last two are observations outside the theorem.
  The C driver matched scalar DP on 280 cases and rejected four invalid calls.
  This does not certify the C loop, linker, caller, ELF or elapsed time.

## Reproduce and decide

From the trusted revision above with the pinned Lean toolchain, Python 3.10+,
GNU binutils and GCC on AVX2 Linux, run:

```sh
python3 scripts/test-vertical-decode.py
python3 scripts/test-vertical-native.py
python3 scripts/test-vertical-release.py -v
python3 scripts/test-runtime-publish.py
python3 scripts/test-portable-release.py
python3 scripts/check-linux-seed.py  # independent RV64/QEMU reconstruction
```

The release test creates disposable commits. It checks the GNU assembler
encoding, Lean witness, sources and complete replayed ZIP. Nine alternate
images and the inline proof must not replace the prior ZIP. The unmodified
registry does not grant this profile. No fixture bundle is a release.

**For the authority:** decide whether the proposed task, bare VEX grammar,
normal-completion assumptions and two static metrics match the intended use.
If approved, coordinate the registry change with the sealed demo proof-input
revision and registry digest (`bootstrap/host.txt` rows 577 and 188), the
portable provenance check and a verified host rebuild. Appending a key alone
invalidates the existing whole-file seal. The repaired publisher selects only
the requested object from the pinned snapshot, in either order. A one-byte
change solely to the other entry still invalidates the seal. Recheck both
profiles under the authorized snapshot before publication.
