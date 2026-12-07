# Certified release: what the bundle proves

The authority pins a versioned key from `config/runtime-policies.json`, not a candidate-supplied cost function. Review must fix the task, target, inputs and initial conditions, observable behavior, effects and termination/progress, competitors, metrics and external assumptions. A checker cannot discover that a reviewed model omitted an instruction, an interface or a physical assumption. Protect the registry, checkout, Lean toolchain, caches and publication directory. This is not a sandbox for untrusted Lean code.

`Released c bytes` in `FormLang/Runtime.lean` requires all of the following in every permitted hardware world and starting case:

* Global task correctness plus the specified case behavior for the exact artifact. Worlds, cases and resource types cannot be empty.
* All reviewed boundary preconditions/effects are discharged (`boundaryOK`), and whole-artifact cost equals body plus boundary overhead, for every declared resource. A modular proof should compose caller and callee evidence, including wrappers, allocation and copies. Unresolved external assumptions belong in the contract, not private axioms.
* No globally correct competing byte string weakly improves every declared metric and strictly improves one on that case. The claim is relative to the reviewed model, not universal physical optimality.
* If the contract requests minimum runtime, also prove no globally correct competitor takes fewer modeled cycles on that case. Measurement does not discharge this obligation. A direct proof and a proof via a cost-complete compiler stack are both accepted if they establish the same proposition about the final bytes.

The publisher stages a regular file (current cap 1 MiB), checks the exact named Lean theorem and its transitive axioms, and atomically publishes a ZIP proof bundle, not a bare executable. `scripts/compile-image.sh` remains the development-image path. `scripts/build.sh` uses the same certified publisher for approved Form ISA profiles. No physical CPU or Form ISA profile is currently approved.

```sh
d=$(mktemp -d)
printf '\001\000' > "$d/candidate"
scripts/release-runtime.py "$d/candidate" "$d/copy.zip" --profile demo-copy/toy-v4/certified --certificate FormLang.Experiments.RuntimeReleaseDemo.fullCert
unzip -l "$d/copy.zip"
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
```

The toy example accounts for arbitrary common timing overhead and certifies both byte size and modeled cycles. Cycle-only, source-only and benchmark evidence cannot publish an artifact. Trust in the policy's fidelity to the intended task, dependencies and toolchain is explicit; a bundle is proof evidence, not a cryptographic publisher signature.
