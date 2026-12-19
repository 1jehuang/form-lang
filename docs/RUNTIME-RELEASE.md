# What release certification means

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

A **release spec** says what the artifact must do, in which environments,
and against which alternatives and costs it is compared. A proof shows
that particular bytes meet the spec. Approval is a separate decision:
`--spec KEY` selects an entry in the reviewed registry, not an arbitrary proof.

Only `demo-copy/toy-v6/exact-scope` is approved in the
[registry](../config/runtime-policies.json). It admits exactly `01 00` in a
toy copy-and-halt model. **No Form ISA or physical CPU release spec is approved.**
A checked program, reproducible kit or passing benchmark is not a release.

## One decision about final bytes

The [four levels](../README.md#four-levels-one-release-contract) do not have
different release standards. The reviewer fixes a contract `c` and an
artifact boundary. The proof must establish `Released c bytes` for the
**complete artifact at that boundary**. The predicate has no source-language
parameter. A compiler, optimizer, GPU search or foreign caller cannot grant
approval. In particular:

* `--build` checks the source and submits the **packed Form ISA** image, not
  a source hash or its proofs, to the same publisher as `--publish`.
* `--publish` starts with bytes. For x86 `--assembly` output, assemble and
  link as required by the contract first. A proof about an inline block
  cannot certify a callable function, object or application surrounding it.
* For a Rust or C adapter, include all in-scope arguments, translations,
  copies, memory accesses and returns. A leaf-only proof leaves the caller's
  obligations open. Local `trust` declarations do not satisfy release gates.
* `--unverified` is not accepted by either publication command. Even bytes
  built separately must pass the same final check; this is not a claim
  about which compiler produced a supplied file.

Check [sys_release_iff_asm](../FormLang/SysRelease.form) with
`./form --check FormLang/SysRelease.form`. For any common relation between
portable code and final bytes, well-formed Sys and assembly have the same
set of releasable images. Sys can emit any well-formed ISA list with
`asm`; compiling well-formed Sys produces such a list. In the Lean reference,
[Sys.released_iff_isa](../FormLang/Sys/Release.lean) gives the corresponding
result for a common partial packer and contract. `inline_eval_iff` also preserves
the final state and resource vector of a terminating evaluation. This is
not a theorem about arbitrary `machine` strings, loaders or native CPUs.

## One ADD, two surfaces

From a trusted **full checkout** with the pinned Lean toolchain:

```sh
d=$(mktemp -d)
printf 'P 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n' > "$d/sys.form"
printf 'A 1 1 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n' > "$d/asm.form"
./form --kind form "$d/sys.form" "$d/sys.bin"
./form --kind form "$d/asm.form" "$d/asm.bin"
cmp "$d/sys.bin" "$d/asm.bin"
./form --check-runtime "$d/sys.bin" --policy FormLang.Experiments.ReleaseAdd.policy \
  --certificate FormLang.Experiments.ReleaseAdd.certificate
```

This opt-in policy check does not approve the ADD spec. The [ADD model](../FormLang/Experiments/ReleaseAdd.lean)
permits any finite sequence of ADDs writing `r2` from `r0` or `r1` in either
operand position. All initial register values are arbitrary 64-bit words.
Only the two single-record operand orders compute the sum at minimum cost:
one record, 32 bytes. Swapping the operands needs `swappedCertificate`;
repeating the ADD is functionally correct but strictly dominated. There are
no data accesses or wrappers in this model, and no hardware timing claim.
[ReleaseSurfaces.lean](../scripts/ReleaseSurfaces.lean) proves the exact
classification through the ISA assembler and eight-byte host word packer,
including the low-64-bit interpretation of the ADD result.

## Publish and replay the toy

**Migration:** Use `--spec` instead of `--profile`. Release and evidence
manifest formats now end in `-v2` instead of `-v1` and use `spec` instead
of `profile`. There are no aliases. Replay old archives with the matching
trusted historical checker. In Lean, use `Runtime.Spec` and `.spec` for
the task and timing model of a single world. The full contract is still
`Runtime.ReleaseContract`; the diagnostic `--policy` option is unchanged.

In a trusted checkout or kit on Linux x86-64, use fresh names:

```sh
printf '\001\000' > candidate.bin
PATH='' ./form --publish candidate.bin copy.zip --spec demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

The [publisher](../bootstrap/publish.form) checks the full candidate snapshot,
registry, proof sources, comparator and checker pin. The ZIP contains
`artifact.bin`, `manifest.json`, eight Form proof sources, comparator,
registry and checker digest. It records the reviewed proof-input revision,
not live HEAD. It is neither a signature nor a copy of the checker. To replay,
unpack a trusted bundle into a fresh directory, rerun with the matching
trusted `form`, `artifact.bin` and a new ZIP name, then compare whole ZIPs.

For the toy, the artifact and the **whole ZIP** each have a 1 MiB ceiling. A fitting input
may not fit the archive. Publication checks staged bytes before one rename.
Refusal preserves the destination under the [file assumptions](FORM-PROCESS.md#file-publication-and-reboot).

| Other interface | Scope |
| --- | --- |
| `--publish` with `FormLang.Experiments.RuntimeReleaseDemo.fullCert` | Also requires Git and [live Lake checks](FORM-PROCESS.md#git-and-lake-calls) of the pinned [witness](../scripts/ReleaseWitness.lean) against one revision. Exact theorem and admission equivalence, only `propext`, `Classical.choice` and `Quot.sound` transitively. No fallback. |
| `--check-release CANDIDATE --spec KEY [--evidence ZIP]` | Sealed Form check. Evidence is not publication. |
| `--check-runtime CANDIDATE --policy MODULE.policy --certificate MODULE.proof` | Live Lean diagnostic only. |
| `--build SOURCE ZIP --spec form-isa/KEY --certificate MODULE.proof [--rv64-seed ELF]` | Requires approval. Passes the packed image to the named witness. A supplied seed must match the 42700-byte pin. `config/review/` cannot authorize this. |

Trust the seed, checkout, registry and publication directory. Live checks
also trust the toolchain, environment and caches. Never run untrusted Lean.

## Registered Lean policies

For non-toy publication the [registry reader](../bootstrap/registry.form)
selects exactly one reviewed spec. Its `policy` names a Lean contract.
`scope` must be nonblank. `metrics` must be nonempty; `assumptions` may be
empty. Every entry in either list must be a nonblank string. No unknown
or duplicate fields are accepted. These labels are for human review: the
checker cannot tell whether prose describes the right real-world problem.

The [generated witness](../bootstrap/runtime.form) checks the exact named
proof against the literal bytes, audits its transitive axioms and requires
the policy's `runtimeMinimum` to equal the registry's `runtime` boolean.
Both directions matter: the manifest must neither add nor drop a runtime
claim. The diagnostic `--check-runtime` has no registry to compare. Live
checks require a successful process **and** its exact final receipt line.

The [publisher](../bootstrap/contract.form) checks the entire registry,
`lean-toolchain`, the named policy and proof modules, `Runtime` and
`RuntimeMemory` against one Git commit. The ZIP contains the checked bytes,
the generated witness, those Lean source files and a manifest identifying
the selected entry, toolchain and revision. This is not a snapshot of every
transitive import. Replay in the matching trusted checkout. The live path
limits the artifact to 1 MiB and the ZIP to 8 MiB; source, witness and
tool limits can refuse smaller inputs too. There is no fallback to a
different witness or policy.

## Review obligations

Fix the task, inputs, initial state, effects, progress, allowed worlds,
competitors, metrics and external assumptions **before** comparing bytes.
[Runtime.Released](../FormLang/Runtime.lean) and its [Form encoding](../FormLang/Release.form)
require nonempty worlds, cases and metrics. For every allowed world:

1. **Exact scope.** The reviewed reference and permitted views correspond
   both ways, including behavior, costs, boundaries and attempted accesses
   for *all* artifacts. This cannot repair an incomplete physical reference.
2. **Correctness and memory safety.** Meet the whole task and specified case
   behavior. Every attempted read, write or free at every reachable prefix
   must be valid in its pre-state, including failed attempts, nontermination
   and in-scope foreign code. Check live allocation and instance identity,
   address limits, span, alignment, permissions, initialized reads and base
   address for free. An empty inventory requires no attempts. This is not
   a data-race or leak-freedom guarantee.
3. **Boundaries.** Discharge `boundaryOK`. Each metric equals body plus
   crossing costs, including wrappers, allocation and copies.
4. **Optimality.** No globally correct rival may improve one metric without
   worsening another on that case. If requested, prove minimum modeled
   cycles too. Measurements do not suffice.
5. **Zero-cost safety.** Each functional competitor, even unsafe, must have
   one safe correct replacement no worse across *all* cases, metrics and
   cycles. `paretoFunctional` and `runtimeFunctional` then apply even to
   unsafe rivals. `rejectsCostlySafety` rules out release if this fails.

## Why only one program passes

[ReleaseToy](../FormLang/ReleaseToy.form) has two legal terminating copies.
Every executed copy reads initialized byte 0 and writes byte 1. `dAttemptsValid`
covers all artifacts, including prefixes without halt. [Local costs](../FormLang/ReleaseToyCost.form)
are 2/4 cycles (short/long) for `01 00` and 4/8 for `02 00`, both two bytes.
Arbitrary common per-case overhead preserves the ordering. The second is
correct but dominated. [dAdmission](../FormLang/ReleaseDemo.form) proves
release iff the complete generated byte list matches. [ReleaseWitness](../FormLang/ReleaseWitness.form)
binds `demoLiteral` and `demoComparator` to this result.

[The guest](../bootstrap/release.form) takes length in word 524288 and one
zero-extended byte per word from 524289. It clears verdict 524287 and sets
it only for length two and words 1, 0. It never executes the candidate.
The caller owes a complete immutable frame. The logical comparison does not
prove that the compiled guest implements it or that the shared model
primitives represent physical hardware.

## Reproduce the release checks

Run `bash scripts/check-release.sh` from a trusted, committed checkout with
Git, Python, Lean/Lake, GNU binutils and QEMU RV64. This is also part of
`scripts/reference-bootstrap.sh --check-reference`. It checks both witnesses,
the packed ADD proof, sealed replay and refusal, and the [AVX2 example](LEVENSHTEIN-RELEASE.md#technical-review).
Tests of successful non-toy publication use disposable Git repositories,
not the shipped registry. They compare complete ZIPs and check that refusals
leave prior outputs intact. The AVX2 proposal is a static leaf spec, not
a whole-executable or cycle certificate.
