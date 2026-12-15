# Certified release: what the bundle proves

The authority pins a versioned key from `config/runtime-policies.json`, not a candidate-supplied cost function. Review must fix the task, target, inputs and initial conditions, observable behavior, effects and termination/progress, competitors, metrics and external assumptions. A checker cannot discover that a reviewed model omitted an instruction, an interface or a physical assumption. Protect the registry, checkout, Lean toolchain, caches and publication directory. This is not a sandbox for untrusted Lean code.

`Released c bytes` in `FormLang/Runtime.lean` requires all of the following in every permitted hardware world and starting case:

* Scoped hardware exactness (`hardwareExact`): both directions of correspondence between the reviewed reference worlds and the model’s permitted worlds, including the whole profile, behavior, metrics and boundary accounting for all bytes, not just the candidate. A reference can permit many values for unknown details. This does not establish that the reference exhausts physical silicon: source fidelity and scope remain review obligations. An exploratory hardware description alone is not eligible for certification.
* Global task correctness plus the specified case behavior for the exact artifact. Worlds, cases and resource types cannot be empty.
* **Mandatory memory safety:** for each permitted world and case, every read, write or free attempted at any reachable prefix must satisfy `Runtime.Memory.Valid` in its pre-access state. This includes failed attempts, nonterminating executions and wrapper/foreign code in scope, not merely the final state. The independently reviewed reference fixes the access relation and address limit for every candidate and competitor. An optimizer can delete, reorder or introduce accesses provided the resulting bytes still satisfy the behavior contract and all their accesses are valid. No ownership syntax or single proof strategy is prescribed.
* **Review boundary:** the reference must faithfully derive all attempts, live allocations, instance identity across address reuse, permissions, width, alignment and initialized bytes from actual execution. An empty inventory is sound only for code with no such attempts. The release theorem cannot repair an incomplete reference. This sequential access predicate is not by itself a data-race, leak-freedom, or physical hardware guarantee.
* All reviewed boundary preconditions/effects are discharged (`boundaryOK`), and whole-artifact cost equals body plus boundary overhead, for every declared resource. A modular proof should compose caller and callee evidence, including wrappers, allocation and copies. Unresolved external assumptions belong in the contract, not private axioms.
* No globally correct competing byte string weakly improves every declared metric and strictly improves one on that case. The claim is relative to the reviewed model, not universal physical optimality.
* **Safety is zero cost** (`safetyFree`, `ReleaseContract.SafetyZeroCost`): in every permitted world, every functionally correct byte string (correct task behavior, memory-safe or not) has a memory-safe correct byte string that is no worse on every case, every declared metric and modeled cycles. Bug prevention therefore never forces a slower program: `Released.paretoFunctional` and `Released.runtimeFunctional` extend the optimality claims to all functionally correct competitors, including unsafe ones. `rejectsCostlySafety`: if an unsafe correct program beats every safe one on some metric, the contract cannot release anything; fix the contract or the safety requirement, not the proof.
* If the contract requests minimum runtime, also prove no globally correct competitor takes fewer modeled cycles on that case. Measurement does not discharge this obligation. A direct proof and a proof via a cost-complete compiler stack are both accepted if they establish the same proposition about the final bytes.

The publisher stages a regular file (current cap 1 MiB), checks the exact named Lean theorem and its transitive axioms, and atomically publishes a ZIP proof bundle, not a bare executable. `scripts/compile-image.sh` remains the development-image path. `scripts/build.sh` uses the same certified publisher for approved Form ISA profiles. No physical CPU or Form ISA profile is currently approved.

```sh
d=$(mktemp -d)
printf '\001\000' > "$d/candidate"
scripts/release-runtime.py "$d/candidate" "$d/copy.zip" --profile demo-copy/toy-v6/exact-scope --certificate FormLang.Experiments.RuntimeReleaseDemo.fullCert
unzip -l "$d/copy.zip"
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
```

The toy example accounts for arbitrary common timing overhead and certifies both byte size and modeled cycles. Cycle-only, source-only and benchmark evidence cannot publish an artifact. Trust in the policy's fidelity to the intended task, dependencies and toolchain is explicit; a bundle is proof evidence, not a cryptographic publisher signature.

## Scoped production examples

[Levenshtein function and fragment contracts](LEVENSHTEIN-RELEASE.md) use
`Fn.full` at three interfaces and `Runtime.Released` for both an inline
AVX2 update and a [callable SysV leaf](LEVENSHTEIN-RELEASE.md#callable-avx2-leaf).
The latter includes an unaligned output store and the return-address read.
`python3 scripts/test-vertical-release.py` rehearses the proposed profile
in a disposable checkout. The publisher reads only the approved registry,
not `config/review/`. Neither example is an approved publication profile,
a whole-executable certificate or a cycle claim.
