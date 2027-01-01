# What release certification means

> The six registered specs below use native Form proofs. Historical Lean interfaces are [frozen legacy](COMPLETION.md#m5-form-end-to-end-retire-lean), not required for these commands.

A **release spec** says what the artifact must do, in which environments,
and against which alternatives and costs it is compared. A proof shows
that particular bytes meet the spec. Approval is a separate decision:
`--spec KEY` or a [source header](#from-source-to-certificate) selects an
entry in the reviewed registry, not an arbitrary proof.

This checkout approves **six specs and seven exact images** in the
[registry](../config/runtime-policies.json). A static work report, successful
development build, search or benchmark is not approval.

The [development kit](FORM-HOST.md#package-a-development-kit) checks the
[execution model](../FormLang/ModelIndex.form) and ships it with the compiler.
`--model` exposes the checked program image or system assembly and work report.
This does not extend the registry. For example, accounting for the supervisor's
linked instructions does not certify its response to every possible device
or make a kernel image eligible for `--publish`.

| `--spec` | `--certificate` | Exactly what is priced |
| --- | --- | --- |
| `form-isa/add-u64/v1` | `ReleaseAdd.addLiteral` or `ReleaseAdd.swapLiteral` | r0 + r1 into r2 in either operand order, 1 executed ADD record, 32 bytes |
| `form-isa/double-u64/v1` | `ReleaseAdd.doubleLiteral` | r0 + r0 into r2, 1 executed ADD record, 32 bytes |
| `rv64/copy-zero/v1` | `ReleaseCopy.copyLiteral` | x5 into x6, clear x7, 12 bytes including ECALL |
| `x86-64-inline/levenshtein-vertical/avx2-v1` | `ReleaseInline.inlineLiteral` | Fallthrough register update in placement (0,1), 3 instructions, 12 bytes |
| `x86-64-sysv/levenshtein-vertical/avx2-v1` | `ReleaseVertical.verticalLiteral` | Callable AVX2 leaf including store and RET, 5 instructions, 17 bytes |
| `demo-copy/toy-v6/exact-scope` | `ReleaseWitness.demoLiteral` | Toy copy-and-halt `01 00` only, 2 bytes and modeled cycles |

Only the toy and Form ISA specs require minimum **modeled runtime**.
For ADD it means executed records. None certifies physical timing. The
AVX2 and RV64 certificates use explicit instruction and environment models,
not an approval of the CPU, loader, caller or application.

## From source to certificate

[add.form](../examples/add.form) names its contract with
[`implements "form-isa/add-u64/v1"`](FORM-LANGUAGE.md#name-a-form-isa-contract).
Run from the trusted Linux x86-64 checkout root with the matching checker
and `bootstrap/form.sha256`, pinned `config/runtime-policies.json` and
`FormLang/` proof sources. `--build` also needs the pinned RV64 compiler
seed (`bootstrap/native.elf` here), even though the artifact is **not** RV64.

```sh
./form --check examples/add.form
./form examples/add.form out.bin
./form --build examples/add.form out.zip
```

Each command compiles the source. `--check` writes no image, the second
command writes the checked packed bytes, and `--build` certifies its own
freshly compiled image without reading `out.bin`. A refusal preserves the
previous binary or ZIP under the [file assumptions](FORM-PROCESS.md#file-publication-and-reboot).
Check the exit status before using an existing output.

The host looks up the SHA-256 of the **complete packed image** under the
named key. Here it finds `ReleaseAdd.addLiteral`. The digest only selects
the proof. The checker verifies it against the literal bytes, including
operand order. `y + x` selects `ReleaseAdd.swapLiteral` at the same price:
32 bytes and one executed ADD. A missing or mismatched proof fails. Even
a correct two-record sum loses on [modeled cost](#one-add-two-surfaces).
This proves neither hardware timing nor correctness of the host compiler.

To pin the expected contract or proof independently of the source, append
`--spec form-isa/add-u64/v1`, `--certificate ReleaseAdd.addLiteral` or both
to `--build`. Each supplied value must match. To certify bytes you already
have, `--publish` still requires both:

```sh
./form --publish out.bin from-bytes.zip \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
```

Only registered `form-isa/` contracts can be named in this header.
Ordinary source proofs and development builds do not by themselves certify
final bytes, and a packed image proof does not extend to an ELF or wrapper.

## Can one image satisfy two specs?

**No, for these six specs.** [rPolicyUnique](../FormLang/ReleaseSeparation.form)
proves this for arbitrary complete byte strings, not just the seven images
in the registry. Assign any labels to the six predicates. If two proofs
apply to the same bytes, their labels must agree. Giving any two predicates
different labels rules out that pair.

The toy, arithmetic and RV64 proofs identify exact images. The
[AVX2 controls](../FormLang/ReleaseVectorControls.form) show that every
admissible inline block is 12 bytes and every admissible callable leaf
is 17 bytes. The registered witnesses attain both cost minima, so a longer
encoding cannot pass the Pareto requirement. This also excludes the
18-byte `vLongBytes` variant despite its correct result. It does not prove
that each AVX2 spec has only one possible encoding.

Two pairs share a length. The 32-byte ADD records differ in their source
fields. The 12-byte RV64 copy starts with `93` (hex), while the inline
decoder requires a VEX prefix (`c4` or `c5`) for nonempty code. These
observations distinguish already proved images. They cannot certify a new
image or choose the intended contract.

Run `./form --check FormLang/ReleaseSeparation.form` for the theorem.
[The release regression](../scripts/test-release-form.py) checks the registry
against this list and applies the theorem to all 15 pairs in a single proof
frame. Review this scope when adding a spec.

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
`asm`; compiling well-formed Sys produces such a list. This is not a theorem
about arbitrary `machine` strings, loaders or native CPUs.

## Architecture correspondence

The [system procedure check](FORM-LANGUAGE.md#checking-a-system-against-an-architecture)
and the release check answer different questions. `--architecture` can
pin the source model used to build a system. It is not a release option.
`--build` and `--publish` take the architecture from the reviewed spec and
check the final bytes, including when a different tool produced them.

Every [release judgment](../FormLang/Release.form) contains
`RImplements arch bytes`. The registered `architecture` fixes the input and
output types, enabled inputs, allowed transitions and execution model. Only
the execution relation takes the artifact as an argument. The proof must:

1. Produce a completed execution of these bytes for **each** enabled input.
2. Show that **every** completed execution on those inputs satisfies the
   transition, including whatever memory and register observations it specifies.
3. Exhibit an enabled input with a forbidden output and an equal-length
   string of octets for which no completion on that input is acceptable.
   The alternative can fail to decode. This excludes an empty domain, an
   accept-all transition and an execution model that ignores byte values.

For example, on `r0 = 0, r1 = 1, r2 = 0`, both operand orders of ADD give
one but doubling `r0` gives zero. The two legal programs have the same size.
The [general receipt proof](../FormLang/ReleaseArchitectureControls.form)
recovers a successful run and a same-size change that prevents that result
without assuming a particular architecture or cost policy.

The proof is about the reviewed semantics, not the name of the architecture.
For RV64 the execution witness includes the fetched payload and a path to
the terminal instruction. For AVX2 it includes a decode of the exact bytes
and the resulting inline register state or call exit. Reviewers must still
check the decoder, enabled domain, observations and environmental assumptions
against the intended system. Existence of a completion does not by itself
rule out other diverging executions in a nondeterministic model.

**From another repository**, use the trusted Form checkout as the working
directory and pass absolute paths for the candidate and output. Alternatively,
call its `scripts/release-runtime.py` or `scripts/build.sh` from the producer's
directory. Both forward to the same host. Only promote a ZIP after the command
succeeds. A previous ZIP is deliberately left in place on refusal. A local
build, an independent packaging job or a component proof does not certify a
different artifact. There is no repository exemption or architecture opt-out.

## One ADD, two surfaces

In a trusted checkout, build a native program directly into a certificate.
Then publish the packed output of its assembly equivalent. Their ZIPs must
be identical. No external prover, Git access or executable on PATH is needed
by the Form commands.

```sh
d=$(mktemp -d)
printf 'A 1 1 2 0 1\ntheorem sum : out2 = in0 + in1 by affine\n' > "$d/asm.form"
PATH='' ./form --build examples/image.form "$d/sys.zip" \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
PATH='' ./form --kind rows "$d/asm.form" "$d/asm.bin"
PATH='' ./form --publish "$d/asm.bin" "$d/asm.zip" \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.addLiteral
cmp "$d/sys.zip" "$d/asm.zip"
PATH='' ./form --check-release "$d/asm.bin" --spec form-isa/add-u64/v1
```

The [ADD spec](../FormLang/ReleaseAdd.form) allows all finite sequences of
ADD records writing `r2` from `r0` or `r1` in either operand position. The
[words](../FormLang/ReleaseAddWord.form) use addition modulo 2^64. Initial
register values are arbitrary. [aRunExact](../FormLang/ReleaseAddRun.form)
relates whole-program evaluation to sequential execution in both directions
and gives the exact step count. Both operand orders for sum attain one
record and 32 bytes. Swapping requires `ReleaseAdd.swapLiteral`. Doubling
uses `r0` twice, so use the separate doubling spec, not the sum spec.
There is no data memory or wrapper here. Only records, not CPU cycles, are
charged as runtime.

[The arithmetic controls](../FormLang/ReleaseAddControls.form) prove both
directions for arbitrary byte strings. `aAddExact` admits exactly the packed
rows `(1,2,0,1)` and `(1,2,1,0)`. `aDoubleExact` admits only `(1,2,0,0)`.
Each field is a little-endian u64. The empty program leaves `r2` unchanged,
and even a correct program with two or more records loses on cost. For one
record, input `(r0,r1,r2) = (0,1,0)` distinguishes all three possible sums:
0, 1 and 2. The converse uses the three registered literal proofs, not just
that test input. Run `./form --check FormLang/ReleaseAddControls.form` to
check the classification, distinct operand orders and disjoint specs.

`--build` takes only `form-isa/` keys. It checks the 42,700-byte RV64 compiler
seed against its pin. The full checkout supplies `bootstrap/native.elf`.
In the standalone [kit](FORM-KIT.md), first run `./form --bootstrap "$d/compilers"`
and append `--rv64-seed "$d/compilers/native3.elf"` to `--build`.

Use named registers for the other two images. The first program still
computes a sum, but its operand order changes the packed bytes. The
second doubles one register; [examples/double.form](../examples/double.form)
computes a different expression and is **not** covered by this spec.

```sh
d=$(mktemp -d)
printf 'registers x y result\nresult = y + x\ntheorem sum : out2 = in1 + in0 by affine\n' > "$d/swap.form"
printf 'registers x y result\nresult = x + x\ntheorem twice : out2 = in0 + in0 by affine\n' > "$d/twice.form"
PATH='' ./form --build "$d/swap.form" "$d/swap.zip" \
  --spec form-isa/add-u64/v1 --certificate ReleaseAdd.swapLiteral
PATH='' ./form --build "$d/twice.form" "$d/twice.zip" \
  --spec form-isa/double-u64/v1 --certificate ReleaseAdd.doubleLiteral
```

## Compiler output: RV64 copy and zero

```sh
d=$(mktemp -d)
./form --kind elf FormLang/ReflectedCopy.form "$d/copy.elf"
dd if="$d/copy.elf" of="$d/copy.bin" bs=1 skip=20480 status=none
PATH='' ./form --publish "$d/copy.bin" "$d/copy.zip" \
  --spec rv64/copy-zero/v1 --certificate ReleaseCopy.copyLiteral
```

This certifies the complete payload from offset `0x5000`, not the ELF.
The [spec](../FormLang/ReleaseCopy.form) compares all finite streams over
`ADDI x7,x0,0` and `ADD x6,x5,x7` followed by ECALL, starting from an
arbitrary register file. The model requires the right operand of ADD to be
zero. Instruction bytes are immutable and executable. Handling the trap
and loading the ELF are outside the contract.

[The copy controls](../FormLang/ReleaseCopyControls.form) prove why the
12-byte payload is unique without assuming the fixed fetch image. Start
with `x5 = x7 = 1` and `x6 = 0`. Changing `x6` requires ADD, which first
requires clearing `x7`. Induction on `CopyRun` shows that any `CopyTask`
solution is the exact clear, ADD, ECALL sequence or at least 16 bytes.
`copySpecExact` excludes the longer case by comparing byte counts and
uses `copyLiteral` for the converse. This is a result about that instruction
alphabet, not arbitrary RV64 code.

[The regression](../scripts/test-copy-release.py) applies `copyReflected`
to the compiler's `@payload` proof. `emittedCopyShortest` shows that every
solution no larger than the emitted payload has those same bytes. The test
also checks the ELF suffix and rejects a changed program and a changed byte.

## Publish and replay the toy

```sh
d=$(mktemp -d)
printf '\001\000' > "$d/candidate.bin"
PATH='' ./form --publish "$d/candidate.bin" "$d/copy.zip" \
  --spec demo-copy/toy-v6/exact-scope --certificate ReleaseWitness.demoLiteral
```

The [original publisher](../bootstrap/publish.form) checks the complete
candidate snapshot, proof sources, comparator, registry and checker pin.
It checks `sealedArchitecture` at the literal `01 00` against `demoArch`
in the same sealed job, including on the legacy certificate route. The
assertion is appended only to the checker's copy of the root. Its ZIP
contains the eight original Form proof sources and the comparator alongside
the artifact, registry, manifest and checker digest. The toy accepts only
`01 00`; its archive has a 1 MiB ceiling. See [the toy proof](#why-only-one-toy-copy-passes).

## Check, publish and replay

* `--check-release CANDIDATE --spec KEY [--evidence ZIP]` verifies the
  image, selecting the matching proof. The optional `formlang-check-evidence-v2`
  archive is evidence, **not** publication.
* `--publish CANDIDATE ZIP --spec KEY --certificate MODULE.proof` checks
  the exact choice of proof and produces `formlang-form-certificate-v2`.
  `--build` does the same for a checked, freshly compiled Form ISA image.
  A refusal preserves the destination under the [file assumptions](FORM-PROCESS.md#file-publication-and-reboot).
* To replay a native certificate, unpack a trusted bundle into a fresh
  directory. Use an independently trusted matching Form executable, not
  a binary supplied by the bundle. Check the checker hash. For non-toy
  bundles, run `/path/to/form --check FormLang/Witness.form` there. Then
  rerun `/path/to/form --publish artifact.bin replay.zip` with the same
  `--spec` and `--certificate` and compare **the entire ZIP**. Checking a
  witness alone does not compare the separate file `artifact.bin`.

An archive is not a signature. Trust the checker, reviewed inputs and
publication directory. Use `--spec`, not the retired `--profile`; v2 manifests
use `spec` instead of `profile`. Replay old archives with the corresponding
historical tool. The legacy `--check-runtime` diagnostic and the explicitly
requested toy certificate `FormLang.Experiments.RuntimeReleaseDemo.fullCert`
still involve [external tools](FORM-PROCESS.md#git-and-lake-calls). Neither
is a fallback or an approval route for new specs.

## Registering a native spec

1. Specify the task, worlds, reference view, safety and cost model. Prove
   [architecture correspondence](#architecture-correspondence) and
   [the obligations below](#review-obligations) in Form. Expose a fixed
   `addArch : RArchitecture`, a predicate such as `addSpec : RBytes -> Prop`,
   a theorem `addSpecApproval : RApproval addSpec addArch RTrue`
   (or `RFalse` if minimum runtime is not required), and a theorem for each
   exact byte list in the same module. An approval must imply **all** of
   `Released`, not merely a successful parse or plausible cost.
2. Record the qualified `policy` (for example `ReleaseAdd.addSpec`), the
   `architecture` identifier (`addArch`, visible from that module), nonblank
   `scope`, nonempty `metrics` and `assumptions` lists, and boolean `runtime` in
   the [registry](../config/runtime-policies.json). Use one ASCII identifier
   starting with a letter, up to 80 letters, digits or underscores. The
   architecture is required even for `runtime: false`. The `proofs` list maps
   each unique candidate SHA-256 to `Module.theorem`. The `inputs` list pins
   the exact transitive Form import closure, including the module itself,
   sorted by module stem. Each string is 64 lowercase hexadecimal digits,
   **two spaces**, then the theorem or stem. Reserve `Witness` for the
   generated root. The limits are 32 proof rows and 123 source rows per spec.
3. Review the correspondence to real inputs, implementation, competitors,
   hardware assumptions and units. The checker does not interpret prose or
   establish that a model describes the intended problem. Commit the reviewed
   inputs and registry together. Pin the registry SHA-256 and this revision
   at keys 188 and 577 of [host.txt](../bootstrap/host.txt), respectively.
   The host also pins `Release`, `ReleaseMemory`, `ReleaseData` and
   `ReleaseSeal` independently (keys 185–187 and 480). Updating only a
   policy's closure must not change the meaning of approval or its bytes.
   Rebuild and verify the host and checker pin; rerun the full matrix including
   the toy, replay and mutation tests. Changing only a JSON file is insufficient.
   [check-release-inputs.py](../scripts/check-release-inputs.py) checks the
   files and exact closure against Git. It does not grant approval.

At publication, the [registry reader](../bootstrap/registry.form) uses the
pinned snapshot, not `config/review/` or a caller-supplied policy. The
[publisher](../bootstrap/contract.form) encodes **each candidate octet** as
a term in `FormLang/Witness.form`. The digest selects the proof; it does not
supply its conclusion. `sealedSpec` checks the exact architecture and runtime
setting. `sealedImage` checks the selected theorem against the literal bytes.
`admitted` pairs them in a receipt indexed by the same architecture, runtime
and bytes. [rReceiptImplements](../FormLang/ReleaseSeal.form) derives the final
`sealedArchitecture : RImplements arch sealedBytes` before either evidence
or publication can be written. Imports are resolved only from the
pinned snapshot. The ZIP carries that snapshot, the generated witness,
`artifact.bin`, `manifest.json`, registry and `bootstrap/form.sha256`. The
recorded revision is the reviewed proof input revision, **not** live HEAD.

For these non-toy entries, allow 1–4,096 candidate bytes, 131,072 bytes per
source or registry, and 1,048,576 total source bytes including the generated
root. The normal proof budgets still apply. The host ZIP is bounded at 128
entries and 8 MiB. A fitting candidate can still exceed a checker or archive
limit. Budget exhaustion is a refusal, not a proof of incorrectness.

## Review obligations

Fix the task, inputs, initial state, effects, progress, allowed worlds,
competitors, metrics and external assumptions **before** comparing bytes.
[Released](../FormLang/Release.form) requires nonempty worlds, cases and metrics. For every allowed world:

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
   runtime in the specified units too. Measurements do not suffice.
5. **Zero-cost safety.** Each functional competitor, even unsafe, must have
   one safe correct replacement no worse across *all* cases, metrics and
   cycles. `paretoFunctional` and `runtimeFunctional` then apply even to
   unsafe rivals. `rejectsCostlySafety` rules out release if this fails.

## Why only one toy copy passes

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

Run `bash scripts/check-release.sh` in a trusted checkout with Python 3,
Git history for the pinned revision, GNU binutils and QEMU RV64. The gate
includes [RV64 compiler boundary checks](FORM-COMPILER.md#check-rv64-boundary-encodings).
These are compiler regressions, not additional registered specs. It
reproduces all seven certificate ZIPs byte for byte from their extracted
contents and an independently pinned checker, without tools on `PATH`.
It also checks both ADD surfaces, the non-toy witnesses, changed compiler
output and wrong proof, runtime, architecture and metadata controls. The
[re-seal tests](../scripts/test-release-seal.py) also give altered inputs
fresh hashes, substitute a bytes-blind decoder, swap valid architectures
and check that refusal preserves the previous output.
Private test registries and rebuilt hosts are confined to temporary
folders. No external prover is needed. For AVX2 hardware observations run
[the native example tests](LEVENSHTEIN-RELEASE.md#build-and-check) separately.

## What the kernel reset proof covers

The [reset check](../scripts/test-reset-release.py) compiles
`KernelReset.form` with ordinary proof checking. It binds **all 288 emitted
bytes** and the compiler's `@image` to
[ResetComponent](../FormLang/ReleaseResetLink.form). The test also changes
the store address register and, separately, a high byte of the last word.
Neither altered image may inherit the theorem.

* [Execution](../FormLang/ReleaseReset.form) covers an arbitrary installed
  image of these rows, or their installation over old instruction memory.
  For natural word index `b` and count `n`, a decoded run exists. Every
  completion clears exactly `[b,b+n)`, preserves other memory, and charges
  `n` stores, including zero for an empty interval.
* [Every reachable fetch](../FormLang/ReleaseResetFetch.form) excludes data
  loads. A store can only be the zero write through r19. Assuming the range
  fits the stated writable allocation, the proof establishes validity at
  each such attempt, not just at return.
* [The loop's own execution](../FormLang/ReleaseResetTrace.form) is a trace
  in the [single-word cost model](../FormLang/ReleaseResetFloor.form).
  A free step preserves every observed slot; a paid step may change one.
  If **all** `n` words start nonzero, every rival that clears the range and
  satisfies the frame condition needs at least `n` paid steps.

This is a **component proof, not release approval**. The lower bound is not
for already-zero words, vector stores, elapsed cycles or every release cost.
Neither the whole kernel nor the compiler has a release certificate.
