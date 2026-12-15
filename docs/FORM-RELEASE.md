# Form proof of the toy release

`FormLang/ReleaseDemo.form` proves that the complete byte string `01 00`
is released under the Form port of **`demo-copy/toy-v6/exact-scope`**, and
that no other byte string is released under it. This is the toy instruction
set in `FormLang.Experiments.RuntimeReleaseDemo.releasePolicy`. It is not a
policy for the Form compiler, the RV64 test machine, or a physical CPU.
The registry remains the release authority. The [Form publisher](RUNTIME-RELEASE.md)
accepts the native witness for this entry and no other profile.

```sh
./form --check FormLang/ReleaseWitness.form
python3 scripts/test-release-form.py
```

The first command checks the entire proof closure with the native Form
parser and dependent term kernel. The second checks the reviewed entry in
`config/runtime-policies.json`, exercises proof rejections and runs the
compiled comparison guest in QEMU. Neither command runs Lean or publishes a
candidate. The Python file is a regression test, not a release checker.

## Publish and replay the native witness

`ReleaseWitness.form` closes the release proposition on the two literal
octets (`demoLiteral`) and the all-artifact comparator equivalence
(`demoComparator`). In a trusted kit or checkout:

```sh
printf '\001\000' > toy.bin
PATH='' ./form --publish toy.bin toy.zip --profile demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

The publisher checks the candidate, source pins, proof closure and running
checker pin. The 13 ZIP members are the candidate (`artifact.bin`), manifest,
eight Form proof sources, comparator, registry and checker digest. The
manifest identifies the reviewed proof inputs, **not** the current Git HEAD.
Extract into a fresh directory. From there invoke the matching trusted
`form` binary with the same arguments except for input `artifact.bin` and
output `replay.zip`. Compare the entire ZIP to the original. No copy of the
checker is bundled inside the certificate.

`python3 scripts/test-portable-release.py` independently checks the pinned
source revision, archive contents, byte-identical replay and preservation
of the prior destination on refusal. In contrast, `--check-release` with
`--evidence` writes a check record, not a publication. Asking for the Lean
witness requires the live reference checks, never a silent substitution.

## What is proved in Form

* `ReleaseData.form` represents unbounded naturals and lists by folds.
  `RIsNum` and `RArtifact` are constructor induction evidence, not an
  assumption that arbitrary folds are natural numbers or lists. Octets are
  naturals strictly below 256. `RLe` is the reflexive successor closure,
  `RLt a b` is `a <= b` and not `b <= a`, and `REq` is predicate transport.
  These counts are not wrapping machine words.
* `ReleaseMemory.form` gives the pre-access `RValid` judgment for read,
  write and free. It requires generated fields, a live region, matching
  instance token and end within the address limit. Free requires the base
  address and permission. A read or write requires positive width and
  alignment, an exact multiple of the alignment, and bounds on the entire
  span. Read additionally requires permission and initialization of every
  byte, write requires permission. Flags are propositions about the
  pre-state. A valid event must be constructed, not just an arbitrary
  function returning success.
* `Release.form` encodes the fields of `Runtime.Released` as explicit
  indices and dependent continuations. `RExact` requires both directions
  between reviewed and allowed views, with equality on the entire view,
  including the case carrier, task, cycles, behavior, costs, body, glue,
  boundary predicate, limit and all attempted accesses. `Released` needs
  inhabited worlds and metrics. At **each** allowed world it requires a
  constructed view, inhabited cases and natural charges for every byte
  string. `RObligations` requires global correctness, behavior and safety
  for every attempt in every case, Pareto optimality, boundary satisfaction,
  exact accounting, minimum cycles when requested, and `RSafetyZeroCost`.
  A single safe replacement for each functional competitor must be no worse
  on *all* cases, metrics and modeled cycles. `rReferenceRelease` transfers
  the obligations to every reference view.
* `ReleaseRules.form` derives Pareto and runtime results for competitors
  that are only functionally correct, even if unsafe. It also refutes the
  relevant release conjunct given costly safety, one invalid attempt or one
  dominating competitor. No rule replaces memory safety with timing evidence.

### Concrete proof

`ReleaseToy.form` instantiates the two legal terminating copy programs
`01 00` and `02 00`. This competitor set is the reviewed task definition,
not a conclusion inferred from benchmarks. Every opcode 1 or 2 in a
reachable copy prefix attempts a read of the initialized input at 0 and a
write of the output at 1. Illegal opcodes, halt and end of code stop the
attempt inventory. `dLoadValid` and `dStoreValid` establish validity with
separate one-byte regions and tokens. `dAttemptsValid` proves safety by
list induction for **all** artifacts, including failed or unterminated
prefixes. `dPrefixLoad` and `dPrefixStore` exhibit both accesses even for
`01` without halt. Boundary success requires the last byte to be zero.

`ReleaseToyCost.form` proves natural charges for all artifacts and
`dExact` against a separately spelled reference view. Opcode 0 or 1 costs
one local cycle, every other opcode three. The long case doubles the sum.
The local charges of the two legal programs are respectively 2 and 4 for
short, 4 and 8 for long. Both artifacts have size two. An arbitrary common
natural overhead per case is added to cycles, not size. `dArbitraryOverhead`
exhibits every pair of such overheads. `dRuntimeMinimum` preserves the
ordering under that addition. `dAccounted` proves the exact body-plus-glue
identity separately for both metrics.

In `ReleaseDemo.form`, `dSafetyFree` uses the competitor itself and the
all-artifact safety proof. `dFullCert : DReleased dFirst` discharges the
whole policy with the runtime condition enabled. `dSecondCorrect` and
`dSecondDenied` separate correctness from optimality: the second program
loses on the short case even at zero overhead. `dOnlyFirst` uses global
correctness and that counterexample to prove uniqueness. Finally,
`dAdmission` proves **both** implications between `DReleased` and
`DMatches` for every generated octet list. `DMatches` checks the full
length and the two initial cells. The proof rules out missing cells and
arbitrary extra suffixes, rather than comparing a checksum or a prefix.

## Guest interface and limits

`bootstrap/release.form` is a named register program for this one fixed
profile. It consumes no proof name, model, cost table, or success flag.
Addresses here are **word indices** in the usual guest data area:

| Word | Meaning |
| --- | --- |
| `524288` | Complete snapshot's byte length, unsigned 64-bit |
| `524289 + i` | Byte `i` in one word, zero extended, including any NUL |
| `524287` | Verdict: cleared to 0 before testing, then set to 1 only for length 2 and full words `1, 0` |

The caller must supply a complete, immutable, correctly framed snapshot.
Absent data is not distinguishable from a zero already in RAM, and bytes
outside the declared length are not part of the frame. The guest never
executes the candidate. The test poisons the verdict, verifies frame
readback before execution, and checks both the verdict and unchanged input
after guest shutdown. It exercises the winner, the slower legal program,
truncation, extension, all 16 individual bit flips, stale cells at wrong
lengths and out-of-range words. It also requires type-check rejection of
wrong bytes or reference, a timing-only witness, omitted overhead, a
missing safe replacement, stale token and model-only deletion of accesses.

**Evidence boundary:** the term kernel checks the logical comparison and
release theorem. It does not prove that this register program, its compiler
or the emitted ELF implements the comparison. That link is source review
plus QEMU regression evidence. Likewise the registry check pins the named
entry for regression, not a machine-checked translation of the Lean policy
or proof of its fidelity to a real target. The toy reference and model share
primitive operation definitions. Review of those definitions, the task,
access inventory and assumptions remains essential. The native toolchain,
kernel, transport and execution environment are trusted for these checks.
The guest verdict alone is not a certificate, signature or authorization to
publish. Existing registered-policy checks and exact-snapshot publication
requirements still apply.
