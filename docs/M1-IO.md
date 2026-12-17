# M1: compiler, file and execution evidence

Use the [Form host](FORM-HOST.md) for development. The reference checks the compiler against
Lean and RV64/QEMU. Matching bytes alone proves neither correctness nor origin.

## Reproduce from the checkout root

Start with the [native prerequisites](FORM-HOST.md#reproduce-a-checkout).
For independent checks add Bash, Python 3, GNU coreutils, `cmp`, the pinned
Lean/Lake and `qemu-system-riscv64` (`QEMU` can name it). Use private, fresh
outputs. Do not refresh a pin just to make a changed seed pass.

```bash
set -eu
d=$(mktemp -d)
sha256sum -c bootstrap/native.sha256
python3 scripts/check-lean-free.py
scripts/bootstrap.sh --check-reference "$d/reference"
cmp bootstrap/native.elf "$d/reference/native2.elf"
cmp "$d/reference/native2.elf" "$d/reference/native3.elf"
scripts/check-native-compiler.sh "$d/encoder"
```

- `check-lean-free.py` reconstructs the Linux host from the cold monitor and
  texts, tests the script-free kit with empty `PATH` and rejects stale witnesses.
- [Reference bootstrap](../scripts/reference-bootstrap.sh) boots the pinned ELF
  on `bootstrap/native.form`, then boots its output on the same text. Generation
  three rebuilds `bootstrap/seed.elf` from `pipeline.form`. Compare **whole**
  files, both `compiler{2,3}.bin` and `stage{2,3}.bin` Form pairs and `stage1.ser`.
  The gate also independently reconstructs the Linux host, regenerates Lean
  artifacts, exercises malformed input, proof replays and file faults, and runs
  `nativeSafeCheck`. [NativeAudit](../scripts/NativeAudit.lean) checks transitive
  dependencies of declarations in its imported FormLang modules, including
  private helpers, against `propext`, `Classical.choice`, `Quot.sound`. This is
  not a whole-repository audit. The reference run at `9024131` reproduced the
  seed identified by [native.sha256](../bootstrap/native.sha256).
- `check-native-compiler.sh` is a separate straight-line encoder diagnostic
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

To isolate frontend, guard and codegen regressions or build later Linux and
vector proofs not guaranteed by the bootstrap audit:

```bash
set -e
lake build FormLang.Stage2.{ValidationSys,SysValidate,SysCodegen,ProofInstalled,SimdGuestCall}
for test in M1Validation SysValidate SysCodegen; do
  lake env lean --run "scripts/$test.lean"
done
```

## Toolchain acceptance

Checks below apply to the stated semantics. The open [M1 rows](COMPLETION.md#m1-self-hosting)
include making the real host and devices meet those semantics.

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
- [ ] **C4.** Transfer `NamedParse` and `NamedControl` to the complete running
  assembler, including labels, scratch, proof erasure, malformed input and limits.
- [ ] **C5.** Verify all production transformations through RVV execution,
  relocation, wrapping, aliasing, faults and refusal. `SimdGuest.verified_legal`
  reaches Linux slot 37 RET with a legal staged packet and `Safe`, not arbitrary
  vector programs. See the [compiler](FORM-COMPILER.md).

### Proof checking

- [x] **K1.** `AffineCheck.checkFrame_rv64` and `AffineSource.accepted_rv64`
  relate checked LI/ADD and claim words to the lowered result for every input
  bank modulo 2^64, including constants and aliases. `AffineGuest.run_rv64`
  requires a bounded frame, not an arbitrary exit code.
- [x] **K2.** `LogicCheck.verify_sound` and `LogicLedger.module_sound` cover
  decoded tactics and resolved jobs, including empty index domains, hypothesis
  scope, specialization, ledger induction and ordered `use`.
- [ ] **K3.** `TermKernel.verifyWith_sound` derives typing. `verifyWith_consistent`
  excludes targets convertible to `∀ P : Prop, P`. Prove mathematical soundness
  relative to a stated foundation, not just this syntactic exclusion. Retain
  independent witness replay. See the [kernel boundary](FORM-KERNEL.md).
- [ ] **K4.** `ProofGate.replay_iff` binds claims to sources and one snapshot.
  Complete actual input-to-verdict transfer across imports, parsing, elaboration,
  frames, memoization and collection. Prove all mandatory checks bind the same
  ISA and payload and that a failing check always blocks publication.

### I/O and execution

- [x] **F1 (M1.4).** `HostFile.read_exact`, `HostPacking.pack_exact`,
  `compare_packed` and `LinuxPack.command_exact` cover stable snapshots,
  bounded transfers, narrowing and readback at the model and command boundaries.
  Widths are 1, 4 and 8 bytes. Reject partial cells, but compare even the
  final padded scratch word for empty or unaligned byte lengths.
- [ ] **F2 (M1.4).** `HostFile.install_exact`, `LinuxFile.read_refines` and
  `publish_refines` use descriptor, memory and OS contracts. Verify the complete
  caller, path identity, short transfers, close, readback and rename failure
  handling on the normal `bootstrap/files.form` path.
- [x] **E1 (M1.5).** [read_build_live](../FormLang/Stage2/NativeTrapRun.lean)
  connects the same read, compiler halt, installed scalar bytes and fresh cold
  consumer under C3's safety conditions and `Reliable`. `Application.reflect_trace`
  recovers evaluation. The [Form ELF](FORM-ELF.md) proof is separate.
- [ ] **E2 (M1.5).** `RamHalt` uses byte RAM throughout the payload, with
  immutable decoded code and static mapping. Justify actual reset, PMP/Sv39,
  coherent fetch, live translation, absence of interference, uninterrupted trap
  routing and responsive devices. `ignored_shutdown` shows why a retired
  store cannot imply poweroff.
- [ ] **E3.** [Scalar.Setup.end_to_end](../FormLang/Stage2/ProofInstalled.lean)
  and `Installed.cold` link the audited scalar algorithm to the installed file
  under mounted storage, ABI, hardware and checked-call hypotheses. Derive
  those premises and inter-command control from Linux execution. Authenticate
  the initial checkout and seed separately.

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
