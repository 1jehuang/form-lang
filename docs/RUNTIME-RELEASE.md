# Certified release: what the bundle proves

The authority pins a versioned key from `config/runtime-policies.json`, not a candidate-supplied cost function. Review must fix the task, target, inputs and initial conditions, observable behavior, effects and termination/progress, competitors, metrics and external assumptions. A checker cannot discover that a reviewed model omitted an instruction, an interface or a physical assumption. Protect the registry, Form seed, checkout and publication directory. For live Lean checks also protect the reference toolchain, environment and caches. This is not a sandbox for untrusted Lean code.

`Released c bytes` in `FormLang/Runtime.lean` requires all of the following in every permitted hardware world and starting case:

* Scoped hardware exactness (`hardwareExact`): both directions of correspondence between the reviewed reference worlds and the model’s permitted worlds, including the whole profile, behavior, metrics and boundary accounting for all bytes, not just the candidate. A reference can permit many values for unknown details. This does not establish that the reference exhausts physical silicon: source fidelity and scope remain review obligations. An exploratory hardware description alone is not eligible for certification.
* Global task correctness plus the specified case behavior for the exact artifact. Worlds, cases and resource types cannot be empty.
* **Mandatory memory safety:** for each permitted world and case, every read, write or free attempted at any reachable prefix must satisfy `Runtime.Memory.Valid` in its pre-access state. This includes failed attempts, nonterminating executions and wrapper/foreign code in scope, not merely the final state. The independently reviewed reference fixes the access relation and address limit for every candidate and competitor. An optimizer can delete, reorder or introduce accesses provided the resulting bytes still satisfy the behavior contract and all their accesses are valid. No ownership syntax or single proof strategy is prescribed.
* **Review boundary:** the reference must faithfully derive all attempts, live allocations, instance identity across address reuse, permissions, width, alignment and initialized bytes from actual execution. An empty inventory is sound only for code with no such attempts. The release theorem cannot repair an incomplete reference. This sequential access predicate is not by itself a data-race, leak-freedom, or physical hardware guarantee.
* All reviewed boundary preconditions/effects are discharged (`boundaryOK`), and whole-artifact cost equals body plus boundary overhead, for every declared resource. A modular proof should compose caller and callee evidence, including wrappers, allocation and copies. Unresolved external assumptions belong in the contract, not private axioms.
* No globally correct competing byte string weakly improves every declared metric and strictly improves one on that case. The claim is relative to the reviewed model, not universal physical optimality.
* **Safety is zero cost** (`safetyFree`, `ReleaseContract.SafetyZeroCost`): in every permitted world, every functionally correct byte string (correct task behavior, memory-safe or not) has a memory-safe correct byte string that is no worse on every case, every declared metric and modeled cycles. Bug prevention therefore never forces a slower program: `Released.paretoFunctional` and `Released.runtimeFunctional` extend the optimality claims to all functionally correct competitors, including unsafe ones. `rejectsCostlySafety`: if an unsafe correct program beats every safe one on some metric, the contract cannot release anything; fix the contract or the safety requirement, not the proof.
* If the contract requests minimum runtime, also prove no globally correct competitor takes fewer modeled cycles on that case. Measurement does not discharge this obligation. A direct proof and a proof via a cost-complete compiler stack are both accepted if they establish the same proposition about the final bytes.

## Publish the registered example

Only `demo-copy/toy-v6/exact-scope` is approved. No physical CPU or Form
ISA profile is approved. The toy model includes arbitrary common per-case
timing overhead and certifies both byte size and modeled cycles. The only
admitted artifact is the complete two-byte sequence `01 00`.

```sh
printf '\001\000' > candidate.bin
PATH='' ./form --publish candidate.bin copy.zip --profile demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

The certificate name selects the requested proof, not a different policy:

* `ReleaseWitness.demoLiteral` checks the [native Form witness](FORM-RELEASE.md),
  complete candidate, reviewed registry, comparator, proof sources and
  checker pin. Its reproducible ZIP records the approved proof-input
  revision, not a live checkout claim. It needs no Git, Lean or scripts.
* `FormLang.Experiments.RuntimeReleaseDemo.fullCert` additionally requires a
  trusted Git checkout and [live Lake checks](FORM-PROCESS.md). The host
  compares the relevant files against one Git revision and checks the
  pinned `scripts/ReleaseWitness.lean` in Lean. It requires the exact named
  theorem, both directions of admission for every byte string, and a
  transitive axiom audit allowing only `propext`, `Classical.choice` and
  `Quot.sound`. A missing or failed live check cannot fall back to Form.

The [publisher](FORM-HOST.md) snapshots a regular file and binds the proof to
those bytes, not to a later read of the pathname. It writes a ZIP proof bundle,
not an executable or a cryptographic signature. Both the general artifact
limit and the **whole ZIP** limit are 1 MiB, so not every otherwise fitting
artifact can be archived. The host verifies the staged file before one
same-directory rename. On refusal the previous destination is preserved,
assuming stable private inputs and directory entries, a trusted parent
and unambiguous local rename. This is not a crash-durability guarantee.

## Other commands

* `./form --check-release CANDIDATE --profile KEY [--evidence ZIP]` checks
  the sealed Form proof. An evidence ZIP is not certified publication.
* `./form --check-runtime CANDIDATE --policy MODULE.policy --certificate MODULE.proof`
  checks a named Lean obligation in the trusted checkout. This diagnostic
  grants no approval and publishes nothing.
* `./form --build SOURCE ZIP --profile form-isa/KEY --certificate MODULE.proof [--rv64-seed ELF]`
  requires an approved registry entry. It checks source declarations and
  passes the packed image in memory to the named Lean witness and publisher.
  An optional seed path must supply the same pinned 42,700-byte compiler.
  Test profiles under `config/review/` cannot authorize this command.
* `./form --kind form SOURCE IMAGE` emits a development image only.
  `scripts/release-runtime.py`, `scripts/build.sh` and
  `scripts/check-runtime-release.py` are compatibility launchers for the
  Form driver, not independent publishers.

Use `python3 scripts/test-portable-release.py` for sealed replay and refusal
controls, and `python3 scripts/test-runtime-release.py` and
`python3 scripts/test-runtime-publish.py` for the live reference paths.
Cycle-only, source-only or benchmark evidence is insufficient.

## Scoped production examples

[Levenshtein function and fragment contracts](LEVENSHTEIN-RELEASE.md) use
`Fn.full` at three interfaces and `Runtime.Released` for both an inline
AVX2 update and a [callable SysV leaf](LEVENSHTEIN-RELEASE.md#callable-avx2-leaf).
The latter includes an unaligned output store and the return-address read.
`python3 scripts/test-vertical-release.py` rehearses the proposed profile
in disposable checkouts. The publisher reads only the approved registry,
not `config/review/`. The [technical review](AVX2-VERTICAL-REVIEW.md)
records the source checks and the coordinated reseal needed to preserve
the toy profile. Neither example is an approved publication profile, a
whole-executable certificate or a cycle claim.
