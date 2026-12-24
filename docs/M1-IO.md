# M1: compiler, file and execution evidence

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

Use the [Form host](FORM-HOST.md) for development. The reference checks the compiler against
Lean and RV64/QEMU. Matching bytes alone proves neither correctness nor origin.

## Reproduce from the checkout root

Start with the [native prerequisites](FORM-HOST.md#reproduce-a-checkout).
For independent checks add Bash, Python 3, GNU coreutils, `cmp`, the pinned
Lean/Lake and `qemu-system-riscv64` on `PATH` or set `QEMU` to its absolute
path. The Lean encoder test needs the executable path. Use a private, executable
temporary filesystem. Do not refresh a pin just to make a changed seed pass.

```bash
set -eu
QEMU=$(command -v "${QEMU:-qemu-system-riscv64}")
export QEMU
d=$(mktemp -d)
sha256sum -c bootstrap/native.sha256
python3 scripts/check-lean-free.py
scripts/bootstrap.sh --check-reference "$d/reference"
cmp bootstrap/native.elf "$d/reference/native2.elf"
cmp "$d/reference/native2.elf" "$d/reference/native3.elf"
scripts/check-native-compiler.sh "$d/encoder"
PATH='' ./form --bootstrap "$d/host"
cmp form "$d/host/form3"
PATH='' "$d/host/form3" --audit
for f in native2.elf native3.elf pipeline.elf compiler2.bin compiler3.bin stage1.ser stage2.bin stage3.bin; do
  cmp "$d/reference/$f" "$d/host/$f"
done
```

- `check-lean-free.py` reconstructs the Linux host from the cold monitor and
  live texts. Separately it mounts the frozen controls below, runs that cold
  compiler on the live checkout with empty `PATH` and compares the entire
  rebuilt `form` to the installed file. It tests the script-free kit with empty `PATH` and rejects stale witnesses.
  For each scalar and vector ELF it sets `RLIMIT_FSIZE` only in the child.
  Zero and one-byte-short limits preserve absence or the previous inode.
  An exact limit installs a regular `0600` file with the expected bytes,
  leaving an old hard link intact. Live and dangling symlinks are refused.
- [Reference bootstrap](../scripts/reference-bootstrap.sh) boots the pinned ELF
  on `bootstrap/native.form`, then boots its output on the same text. Generation
  three rebuilds `bootstrap/seed.elf` from `pipeline.form`. Compare **whole**
  files, both `compiler{2,3}.bin` and `stage{2,3}.bin` Form pairs and `stage1.ser`.
  The gate also independently reconstructs the Linux host, regenerates Lean
  artifacts, exercises malformed input, proof replays and file faults, and runs
  `nativeSafeCheck`. [NativeAudit](../scripts/NativeAudit.lean) checks transitive
  dependencies of declarations in its imported FormLang modules, including
  private helpers, against `propext`, `Classical.choice`, `Quot.sound`. This is
  not a whole-repository audit. The reference run with proof tree `6198c1dd`
  audited 73,151 declarations across 1,591 modules and reproduced the pinned
  [native seed](../bootstrap/native.sha256). All eight outputs matched an
  independent empty-`PATH` bootstrap. These counts describe that run only.
- The [Form encoder check](FORM-COMPILER.md#check-rv64-boundary-encodings)
  runs on its own without a reference toolchain. It covers literal expansion,
  branch field equations and the actual linked bytes of two boundary cases.
- `check-native-compiler.sh` also runs a legacy straight-line encoder diagnostic
  with a host-built monitor/ELF shell. `NativeRuntime.total` covers up to 2,048
  complete four-word records, short literals, add, truncated subtract, word
  memory and fence. Check framing and nonoverlap before entry. Never run or
  publish a rejected prefix, even if earlier records succeeded.

## Native fixed point

Names below refer to `FormLang.Stage2`, principally `NativeBootstrap`.
`self_reference` proves that the fetched Form compiler produces the reference
ELF from its printed Sys source. `two_native_generations` concerns instruction
lists. The stronger [self_hosted](../FormLang/Stage2/NativeSelfHosting.lean)
starts from ELF bytes and boots the first result again with fresh state.
Only the initial retirement counters are arguments. No supplied safety test
or execution trace is required. The modeled boot stub, monitor report and
poweroff request are not evidence of physical delivery.

[BootstrapAudit](../scripts/BootstrapAudit.lean) also covers the earlier
Form word machine. `ValidationSys.frontend_gen` and `SysCodegen.codegen_gen`
identify actual Sys constructions with the streaming and worklist programs.
`stage1_spec` covers every serialized statement. `pipeline_with_length` adds
the cursor. `two_generations` fetches the first result with separate fresh
data, not finite hardware RAM. For underlying calls, tags, arenas and `mvcgen`
see `Sys.Call.BSteps.bounded`, `tri_peak`, `Sys.Data.Triple.matchT`,
`Sys.Arena.alloc_arena` and `Sys.WpCtl.Triple.of_D`. The tight `2*n+1` stack
example for `tri` is not a universal inferred depth budget.

For a proof-only rebuild of the same roots and separate execution controls:

```bash
set -e
mapfile -t roots < <(sed -n 's/^import \(FormLang\..*\)/\1/p' scripts/NativeAudit.lean)
lake build "${roots[@]}"
lake env lean scripts/NativeAudit.lean
for test in M1Validation SysValidate SysCodegen; do
  lake env lean --run "scripts/$test.lean"
done
lake env lean --run FormLang/Stage2/LinuxExecCheck.lean
lake env lean --run FormLang/Stage2/LinuxPackCheck.lean
python3 scripts/test-proof-replay.py
python3 scripts/test-term-replay.py
python3 scripts/test-logic-native.py
python3 scripts/test-affine-native.py
```

If [proof replay](../scripts/ProofReplay.lean) reports `stale seed source`
after a bootstrap edit, do not accept the cached receipts. Lake can reuse
an `include_str` value even when its input file changed. With no other Lake
build active, move aside just the generated seed trace, rebuild the imports
and rerun replay:

```bash
set -e
trace=.lake/build/lib/lean/FormLang/Stage2/LinuxSeedSource.trace
if test -f "$trace"; then mv "$trace" "$(mktemp -d)/"; fi
lake build FormLang.Stage2.ProofVectorReceipt FormLang.Stage2.LinuxStartTruth
python3 scripts/test-proof-replay.py
```

This refreshes the embedded sources, not the binaries. Both the core and
live images still have to match their respective sources.

## Toolchain acceptance

A check below applies to the named semantics and preconditions. It does not
certify a platform. The [M1 rows](COMPLETION.md#m1-self-hosting) retain the
outstanding deployment and coverage requirements.

### Ordinary Linux command

[LinuxSeed](../FormLang/Stage2/LinuxSeedSource.lean) reconstructs two complete
images. `LinuxSeed.verify` uses [frozen controls](../bootstrap/core/) mounted
as `bootstrap/{imports,parse,term,module,driver,compile}.form` (slots 9, 10,
11, 16, 22, 23 respectively). `LinuxSeed.Live.verify` uses the production
files at those paths. Both images contain all 57 modules at slots 7–63,
including `architecture` and `obligations` at 62 and 63. The
[table witness](../FormLang/Stage2/HostedDriverTableText.lean) checks 752
rows and 32,121 bytes, including the `data` fold template (102), the allocator
source path (299) and `arg3` (708). This does not prove their use by
the live driver. `shared_code` gives identical extracted code for the
other listed programs when both checks pass. Neither check authenticates
the checkout or proves execution of the host emitter. The core is a build
stage, not a selectable CLI mode.

For a verified live image, [LiveHost.execute](../FormLang/Machine/LiveHost.lean)
locates each generated body at its loaded address. Slots 7–19 realize the
fuel-bounded guest run from a valid entry. For slots 20–63, return requires
stack, entry and memory conditions, a safe source path and a service contract.
Execution with a concrete provider also requires `Provides`. These
[machine proofs](MACHINE-PROOFS.md) do not guarantee Linux service responses.

The command and installed-truth results below concern **the core image**,
not production `./form` on extended syntax. For `CORE SOURCE OUTPUT` (no flags), start at
[ordinary_process](../FormLang/Stage2/LinuxStartOrdinary.lean) and apply
[Machine.toolchain](../FormLang/Stage2/LinuxStartToolchain.lean). The witness
starts at offset `0x100`, reads three argument pointers, copies the resource
table, and follows the driver, compiler and nested services on the same
translated stack. It takes no file list, parsed plan, proof transcript, ELF,
audit success or exit code as input. The initial conditions are:

- Exact `LinuxSeed.verify` image, immutable instruction bytes and the modeled
  x86 operations, stack, depth, mappings and isolation. `Args.Initial` requires
  the three mapped C strings, sufficient space for the copied arguments,
  DF clear and zeroed host BSS. The source must have a root name, root
  reads follow the final component, neither operand starts with `-` and
  the destination has a legal mode-3 basename and fewer than 4,096 bytes.
- `Resolve.Mounted` supplies honest observations of a stable input world and
  word bounds on reached metadata and replies. It does **not** promise that
  files exist or reads succeed. File replies are external data. A directory
  interpretation of output is needed only after deriving the syscall trace.

The [partition](../FormLang/Stage2/LinuxStartPartition.lean) distinguishes:

1. Failed acquisition or normalization. The first has no slot 16 call. The
   second has one measured normalizer rejection. Both reach exit 1 without
   a proof or output invocation. A successful slot-20 read can still supply
   unusable source, e.g. an empty file or an embedded NUL.
2. [Incomplete measurement](../FormLang/Stage2/LinuxStartGuest.lean). Enter
   slot 21 and its first uncleared guest on the real caller stack. There is
   no invented reply, refusal or exit. `FirstCall.diagnosis` distinguishes
   exhausting the allowance, stuck fetch/step and a returning guest with
   a monitored carry. The latter two preclude clearance at **any** limit
   for this packet. The allowance measures guest instructions externally,
   not an implemented timeout or the term kernel's reduction fuel.
3. A completed compiler refusal. Exit 1, no publication call, and either
   no verifiable candidate or the first failed mandatory proof job. Earlier
   compiler file calls are **reads**, not output submissions.
4. A [submission](../FormLang/Stage2/LinuxStartPublisher.lean). Exit 0 iff
   its actual `renameat` returned zero. This is not inferred from comparing
   old and new file contents. A failed publication exits 1. The exit point
   is the input to syscall 60 at `0x177`, not evidence of parent notification
   or that all log bytes were delivered.

After successful normalization, [Setup.threshold](../FormLang/Stage2/LinuxStartThreshold.lean)
characterizes which limits admit a completed process. If there is one, there is a least
one, and a single completed run works at every larger limit. A positive
minimum pins the first excessive invocation and its proper instruction
prefix at each smaller limit. This neither assumes deterministic OS results
nor proves that some limit always suffices.

### Compiler

- [x] **C1.** `load_text`, `Validated.check_spec` and `agreement` cover framed
  Sys input, `Front.parse`, raw records and 64-bit numeral checks. Validation
  must precede streaming: `0 5 0 0 0` collides with `F` after serialization.
  `SysValidate.guard_spec` detects a suffix such as `F F`, not invalid opcodes.
- [x] **C2.** `compile_file` and `compile_faithful` give exact ordinary scalar
  ELF output, including unexecuted records. `Reloc.words_eq` covers two-pass
  layout including errors. `NativePass`, `NativeReloc` and `NativeElf` handle
  literals, branch patching and packaging. Require registers 0 to 26, supported
  word operations, encodable branches and at most `0xec000` payload bytes
  including ECALL. [compile_decision](../FormLang/Stage2/NativeDecision.lean)
  handles failure too. Frontend rejection clears both cursors. Backend failure
  clears the ELF cursor but may leave valid Form output. `protected_all` and
  `protected_ram` prove finite-word and UART safety even on rejected frames.
- [x] **C3.** [physical_halts_iff](../FormLang/Stage2/NativeApplication.lean)
  relates source evaluation to decoded RV64 ECALL in both directions without
  assuming termination. Require fitting lowering, related initial registers
  and byte RAM, `ReachableSafe`, `AvoidsUART` and confined assembly (`AsmWF` for
  reverse transfer). Observations cover homed registers and mapped data.
- [x] **C4.** [RegisterGuest.verified_decision](../FormLang/Stage2/RegisterGuestResult.lean)
  covers the actual slot-8 caller-visible result for the visible prefix,
  including malformed input, labels, register/scratch limits and output
  bounds. `RegisterGuest.self_compile` identifies the assembler's own
  instruction list. `Decided.quoted` binds the proof-erased source, ISA and
  application payload. For admitted named scalar programs, `named_correct`
  relates forward and backward labels and source paths to the cold file,
  subject to the arithmetic, data mapping and UART conditions above.
- [x] **C5 (mixed machine).** `SimdGuest.safe_of_entry` discharges the
  instruction-safety premise for slot 37. `ProofVector.Verified` and
  `Simd.VectorMixed.Correct` bind reserved rows, patching, relocation and
  wrapping four-lane operations including aliases to the installed payload.
  [Live.Consumer](../FormLang/Stage2/ProofVectorLive.lean) under `ScalarRAM`
  gives either arbitrarily long normal prefixes or a first stop (setup,
  ECALL or a failing source row and pending instruction). `Live.prefix_frame`
  identifies the last translated scalar store or active lane writing each
  changed byte. This is not fault delivery or partial-fault store semantics.

### Proof checking

- [x] **K1.** `AffineCheck.checkFrame_rv64` and `AffineSource.accepted_rv64`
  relate checked LI/ADD and claim words to the lowered result for every input
  bank modulo 2^64, including constants and aliases. `AffineGuest.run_rv64`
  requires a bounded frame, not an arbitrary exit code.
- [x] **K2.** `LogicCheck.verify_sound` and `LogicLedger.module_sound` cover
  decoded tactics and resolved jobs, including empty index domains, hypothesis
  scope, specialization, ledger induction and ordered `use`.
- [x] **K3 (relative).** `TermKernel.verifyWith_sound` derives typing.
  [installed_truth_of_bounds](../FormLang/Stage2/LinuxStartTruth.lean)
  constructs a nontrivial interpretation on `Nat` **before** the run and
  relates each raw term declaration to its checked heap root and truth in
  both the original and countable models. `Issued.truth` uses that submission's
  snapshot. The foundation is Lean plus **explicit hypotheses**, not new
  axioms: an increasing hierarchy of size bounds with an infinite first
  bound and closure below each bound under dependent sums and power sets.
  `CardinalCuts.sizes_iff` characterizes this construction's size parameter.
  Neither existence of this hierarchy nor unconditional consistency follows.
  In the 0.5.0 reference check at `fea65615`, Lean replayed 9,029 explicit
  declarations (4,772 theorems) in 522 FormLang modules, excluding 13
  non-term claims. This includes [SysRelease](../FormLang/SysRelease.form).
  The hosted pass covered 212 roots, checked the architecture witness
  inventories, replayed 206 distinct frames and rejected a mutation of each.
  This is the opposite direction from [porting Lean proofs to Form](LEAN-REFERENCE.md#port-a-theorem-inventory).
  It does not establish that the classifier describes every x86 behavior or
  that [universe conversions](FORM-KERNEL.md#native-term-extensions) agree.
  The [symbolic interner proof](FORM-KERNEL.md#symbolic-level-ram-refinement)
  accounts for search reads, allocation, capacity failure and local fuel in
  a word-RAM block model. RV64 memory comparisons test this correspondence,
  not the correctness of the entire checker executable.
  In the earlier 0.3.0 check of the common grammar, eight positive captures
  exercised both hosts (six ELF comparisons against RV64 and two proof-only
  cases). Replay rejected 29 mutations. Four CLI failures preserved the
  previous file. These are regression results, not coverage guarantees.
- [x] **K4 (measured path).** [Decided.decision](../FormLang/Stage2/LinuxStartResult.lean)
  and `Transaction.link` bind the physical driver verdict to `Walk`, `Claims`
  and `CheckedHeap`, including imports, elaboration, memoization, compaction
  and final roots. Mandatory names occur once, with the same source, ISA
  and bytes after the ELF's `0x5000` header. `Decided.no_file` blocks output
  on a first fault. `Submission.substitutions` fixes the receipt under
  agreement on reached paths, not an assumption of equal whole directories.
  A receipt alone is not execution evidence. See [checker boundaries](FORM-KERNEL.md#trust-boundary).

### I/O and execution

- [x] **F1 (M1.4).** `HostFile.read_exact`, `HostPacking.pack_exact`,
  `compare_packed` and `LinuxPack.command_exact` cover stable snapshots,
  bounded transfers, narrowing and readback at the model and command boundaries.
  Widths are 1, 4 and 8 bytes. Reject partial cells, but compare even the
  final padded scratch word for empty or unaligned byte lengths.
- [x] **F2 (M1.4, ordinary mode 3).** [Reads.occurrence](../FormLang/Stage2/LinuxStartReads.lean)
  and `SourceAt.body` pair each successful read with its mapped lookup,
  size-plus-one probe, actual RAX, kernel bytes and caller cells, even for
  repeated paths. Once the probe is reached, [InputTrace.probed](../FormLang/Stage2/HostedCompileReadBytes.lean)
  proves that success is equivalent to exact length and a successful close.
  `EarlyFiles.traces` retains the optional final failed request, including a
  malformed path with no syscall.
  [Issued.at_prefix](../FormLang/Stage2/LinuxStartJournal.lean) and
  `final_state` replay the actual slot-20 registers, names and bytes. Every
  cut preserves unrelated names. The public entry changes only on successful
  rename. The private entry can remain after cleanup failure. The descriptor
  binding is gone on return. A failed parent close cannot undo a commit.
  `Publication.create_origin` derives the sibling from the preceding sixteen
  returned random bytes, not an assumed collision-free name.

  The [storage contract](../FormLang/Stage2/ProofFileObservation.lean) covers
  exclusive creation, the observed write result, post-write size and the
  bytes returned by offset-zero pread, including its untouched buffer suffix.
  It does not assume successful calls, matching contents or a correct verdict.
  The program clears and compares the scratch window. Interpretation uses a
  pinned, stable local parent, stable descriptor bindings, no competing changes,
  synchronous unambiguous rename/unlink and no hidden directory effects. It
  does not cover crashes, races, durable writes or all CLI file modes.
- [x] **E1 (M1.5).** [read_build_live](../FormLang/Stage2/NativeTrapRun.lean)
  connects the same read, compiler halt, installed scalar bytes and fresh cold
  consumer under C3's safety conditions and `Reliable`. `Application.reflect_trace`
  recovers evaluation. The [Form ELF](FORM-ELF.md) proof is separate.
- [x] **E2 (M1.5, live machine).** [NativeLive.Consumer](../FormLang/Stage2/NativeLiveCold.lean)
  derives decoded fetch and translated data access throughout the scalar
  run from installed bytes. `NativeFetch.halt_iff` and the vector live
  proofs use the evolving byte RAM, not an independently supplied immutable
  payload. Assume the modeled reset, PMP/Sv39 and coherent single-hart RAM
  without interfering writes or stale translations. `Reliable` supplies
  uninterrupted routing and responsive devices. `ignored_shutdown` shows
  why a retired store alone cannot establish shutdown.
- [x] **E3 (ordinary ELF).** `Machine.toolchain` gives the process cases above.
  On a successful submission under the storage contract, `Issued.delivery`
  and `Issued.consume` identify the installed file with the checked candidate,
  its mounted receipt and its [scalar or vector consumer](../FormLang/Stage2/LinuxStartInstall.lean).
  Only claims that concern the program establish properties of it. No arbitrary
  payload termination, physical-platform conformance or seed authentication follows.

### Limits that affect acceptance

- A parsed and scoped input is not necessarily an encodable proof job.
  [separator_limit](../FormLang/Stage2/ModuleGuestDecideWireLimit.lean)
  exhibits two sections totaling 786,432 cells. Inserting the LF takes the
  term job one byte over its limit even though the total wire fits.
- A finite memory prefix is not the entire reservation.
  [native_prefix](../FormLang/Stage2/SimdGuestDecisionBoundary.lean) shows
  why omitting the terminal relocation word can make an independent list
  validator reject a prefix of a frame the running guest actually accepts.
- The remaining [M1.4 and M1.5 obligations](COMPLETION.md#m1-self-hosting)
  include other invocation modes, checking or enforcing guest measurement
  for arbitrary inputs, and justifying the assumed OS, translation, fault
  and device behavior on the deployed system. No theorem authenticates the
  initial checkout. A boot request or shutdown store is not delivery.

## Independent QEMU adapter

Without an explicit RV64 seed, `scripts/native-build.py` delegates to `form`.
To exercise the independent adapter, use a private output and the pinned seed:

```bash
d=$(mktemp -d)
scripts/native-build.py --reference bootstrap/native.elf bootstrap/native.form "$d/compiler.elf" bootstrap/native.elf
cmp bootstrap/native.elf "$d/compiler.elf"
python3 scripts/native-artifact.py --test
python3 scripts/test-native-io.py -v
python3 scripts/test-compile-image.py
```

`Artifact.input` accepts 1 to 131,072 non-NUL bytes. The adapter widens each
byte to a little-endian word and appends zero at the end of the frame starting
at word `0x80000` (physical `0x82400000`). It checks the entire frame before
execution, then requires stopped QMP shutdown and a complete UART counter.
QMP fidelity, cleared surrounding RAM and preservation until entry remain
trusted. Form, relocation and ELF areas start at words `0x200000`, `0x400000`
and `0x500000`. Each output's preceding word holds its exclusive end. Zero
rejects. End equal to Form base allows `A 0`. The adapter checks bounds and
alignment and rejects non-u32 ELF cells rather than truncating them.

### Publish one file

[`publish_bytes`](../scripts/native_artifact.py) compares any reference before
opening the parent once. It rejects nonregular destinations without following
links, exclusively creates a distinct `0600` sibling and checks one full write,
`fsync`, size, offset-zero `pread`, close and both entry identities. A single
same-directory `os.replace` commits. On synchronous failure the prior bytes or
absence survive. Cleanup is best effort and a parent close error cannot undo
rename. Old open handles and hard links still name the old inode.

`NativeFileProtocol.run_refines` models this protocol. `machine_extract` needs
corresponding RAM. `checked_exact` and `checked_reboot` compare even arbitrary
candidates to a trusted reference: integrity, not proof of guest computation.
Trust Python, the private source and parent, no competing changes, coherent
local reads and atomic rename with unambiguous failure. Identity checks are not
locks. No metadata preservation, multi-file atomicity, asynchronous failure or
crash durability guarantee follows.
