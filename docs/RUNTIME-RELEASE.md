# What “runtime optimal” means at release

`FormLang.Runtime.Program c` contains exact final bytes and a mandatory `Guaranteed c bytes` proof: pointwise admission in **every world** permitted by a nonempty, independently reviewed hardware contract. One guessed timing table is not a proof about unspecified timing. The fixed policy identifies the task, target, input and initial-state assumptions, and a nonempty set of allowed input/initial-state cases with a cycle count per case. It is selected by the release authority, not inferred from an implementation's favorite resource. The certificate must establish:

1. These bytes satisfy `p.correct` (the policy must specify target legality, required behavior and termination).
2. For **each** permitted input and initial-state case, and **every other byte string correct for the entire task**, these bytes cost no more under `p.cycles` for that case. A release authority must cover the intended cases, not choose a sample or hide an average in a singleton profile. The model may not quietly exclude legal competitors such as SIMD if the claim is for the whole target.

A program can supply a time lower bound for all competitors and a matching upper bound for itself (`Certificate.ofBounds`). Benchmark results, word counts and a Pareto certificate at a source interface are not this proof. `Certificate.transfer` states additional hypotheses needed to move the result to another model. These hypotheses are not supplied for physical CPUs. `EveryInput` is mandatory at release; it may have no winner even when an aggregate timing objective has one. `Coverage` means an actual admitted program exists for **each** promised task. Declaring a type does not prove coverage.

## Enforced boundary

`scripts/build.sh SRC OUT form-isa/TASK/PROFILE MODULE.certificate [SEED]` compiles to staging and requires proof before publishing any output. The old Lean-free invocation moved to `scripts/compile-image.sh`; it produces a **development image**, as does the bootstrap workflow. Kernel/Rust pilots and arbitrary external compilers do not publish runtime certificates. `scripts/release-runtime.py` also admits already-built artifacts: it checks an immutable private snapshot and replaces the requested output only on success. Protect the output directory and trusted checkout in CI. Pin the required profile key in CI; do not let the candidate choose the task it claims to solve.

Registered profiles are in `config/runtime-policies.json`. The only current entry is an **abstract toy target**, not an approval for RV64, x86-64, or any physical chip. Production hardware-time release therefore fails closed today. A profile review must justify its competition class, correctness semantics and workload timing model; the checker cannot detect a policy defined as “correct means this one binary.” Qualified declaration names use `Module.name`, and the inline proof gate currently caps artifacts at 1 MiB (other checker budget limits can also cause refusal). Use reviewed Lean modules, dependencies and compiler; this is not a sandbox for untrusted build hooks.

## Try it

```sh
d=$(mktemp -d)
printf '\001\000' > "$d/candidate"
scripts/release-runtime.py "$d/candidate" "$d/released" \
  --profile demo-copy/toy-v3/every-world \
  --certificate FormLang.Experiments.RuntimeReleaseDemo.releaseCert
python3 scripts/test-runtime-release.py
python3 scripts/test-runtime-publish.py
```

The two correct demo programs have equal lengths, but one takes 2 modeled cycles and the other 4. Changing the bytes or substituting a certificate for the opposite timing profile is rejected. This proves the enforcement mechanism works; it is not evidence for physical CPU timing or an optimizer that finds proofs for arbitrary programs.

The crossover regression proves the distinction: totals of 8 versus 10 favor the first artifact, but it loses 4 versus 2 on the short input. Neither artifact can be released under that profile.

## Hardware contract review

For each physical target, record the manual revision and section for each restriction on allowed worlds, the supported ISA/ABI and initial conditions, and the named objective and competitor class. Leave undocumented behavior unconstrained unless it is an explicit environment precondition; never promote a benchmark or typical latency to an architectural requirement. The checker enforces universal quantification, not fidelity of the reviewer’s formalization to a manual or chip. A narrower world set preserves old guarantees with `Guaranteed.restrict`; a changed objective or wider competitor class requires a new proof. Architectural load-count certificates remain separate from runtime-cycle admission.
