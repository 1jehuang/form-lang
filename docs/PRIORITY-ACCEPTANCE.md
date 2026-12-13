# Original five priorities: acceptance record

Updated December 13, 2026. **The original five priorities are not all finished.**
A development gate and a scoped proof are evidence, not a replacement for the
original milestone requirements in `MILESTONES.md`.

## Allocated native trace checkpoint

`b2f4e1d285a22429b4d08d0e055d47dfec5437c5` passed a clean 678-job build
and all five development gates with identical source snapshots. Report:
`five-priorities.Yr0fwhm6`. This includes checked fixed register homes,
GP-relative setup, native FIFO confinement and trace replay under changes to
initial memory outside the pointer region. The native bootstrap audit covered
6,932 declarations in 113 modules. The 42,700-byte compiler matched both
rebuilt ELF files. `4696dda` subsequently passed the focused M4 gate and
added [interleaved outside writes](M4-NATIVE-CONTROL.md). Full hardware
correspondence and physical isolation are not consequences of this model.

## Native compiler and guarded CFG checkpoint

`7354f22963666325c11bfcda9124ff7666fac45c` passed a clean, cache-free
`scripts/check-five-priorities.sh` with identical start and end source
snapshots. Build and all five gates exited zero. The retained report is
`five-priorities.hurMwx2W` under the scratch root.

* The minimal kit rebuilt the entire 42,700-byte RV64 compiler twice with no
  Lean, Lake or host prefix parser. Both generations matched the pinned ELF
  (SHA-256 `a8c632f7b0836f6eca21422a04bba9933cd98acd2027ab6b1fd52dd4dc8af1b4`).
  The reference run audited 5,968 declarations in 80 FormLang modules, traced
  5,229,597 Form instructions, compared five non-self ELFs and checked 16
  native rejection cases plus the maximum text span. See [M1 proof
  scope](M1-FIXED-POINT.md) for execution premises, not just byte equality.
* The RV64 reference emitter now uses the proved two-pass table. M4 checks
  guarded native trace projection and empty local buffers at load sites.
  `eef0e95` separately passed the M4 model gate and adds exact emitted-byte
  admission for the direct-register CFG model. Neither is a general proof
  of register allocation, hardware memory ordering or physical timing.

Earlier checkpoints below describe the evidence available at their revisions.

## Registered paired image and resume checkpoint

The [completion checklist](COMPLETION.md) tracks all six milestones, the
Framekernel handoff and release checks. A clean detached build at
`abac2ffd963f081c36461e2993974577f12e7132` passed all five development gates
with identical source snapshots. Report: `five-priorities.FCJZUn5u` under
the scratch root. The run included:

* [All nine paired function bindings](ARCHITECTURE-COVERAGE.md), three
  external inventory mutations, 74 image mutations and fresh paired boots.
* Both jobs' memory and TLB checks for three peer slices and 256 payload
  words per slice, including global-shadow and PKRU denial controls.
* Static CFG fence placement and trace projection, with 259 M4 declarations
  audited. No claim of native CFG/SC equivalence follows.
* 1,500 Sys raw-record controls, 18 traversal controls and 16,518 host/Lean
  prefix decisions. The raw guard is not yet integrated in the seed binary.

`766e845` subsequently passed a library rebuild and paired data regression
with the both-tenant bounded receipt theorem. Isolated publication and
release-refusal tests passed separately on the toy policy. The registry still
has no independently approved production policy.

## Linked context-return checkpoint

A clean detached run of `scripts/check-five-priorities.sh` at
`6455282fdfd89d93328e86f55c1c0738879fc78f` passed build, M5, M6, M4, M2 and
M1 with identical source snapshots. Report: `five-priorities.IjJsz4EI` under
the scratch root. This includes the last-live-job timer proof through the
wrapped dispatcher and decoded POP/IRETQ, plus six new restore controls for
74 independent image mutations. It does not include the later finite
interference and guest-PC proofs.

At `8f13408`, an independent clean build completed all 518 jobs. The fresh
paired boot regression passed all 74 mutations and tested the flags and
returned instruction at all 68 guest body PCs. This run includes `e826c1c`'s
finite interference proof. See `boot-refinement.IddEwg5V/guestreturn.log` and
`M5-NATIVE-EXECUTION.md` for the model boundary. Resumed payload and page
translation, segment-load success, and eventual rescheduling are not derived.

## Earlier reproduced checkpoint

Commit `2fda96d6aa69c515abfab2b37a75b909b2f129c0` passed the expanded
`scripts/check-five-priorities.sh` in a detached worktree with unchanged start
and end source snapshots. Build, M5, M6, M4, M2 and M1 gates all exited zero.
The report is retained locally as `five-priorities.4saW9xTl` under the scratch
root. External framekernel, toolchain and emulator dependencies remain explicit.

In a detached worktree, set `FRAMEKERNEL` to the absolute path of the
framekernel checkout. The default `../rust-kernel` is relative to the worktree.
This checkpoint started with no `.lake` build cache. The subsequent `ae553fd`
record-validation proof passed the library build, bootstrap axiom audit,
16,518 differential cases and reference bootstrap separately. The subsequent
`22a1dd1` image-to-dispatch theorem passed the full library build and a fresh
`scripts/check-boot-refinement.sh` run in a detached checkout. The audit and
four-call image regression are in `boot-refinement.QRRMEBIz/cold-boot.log`.
The witness uses a specified cold supervisor environment and five write
translations. This does not prove firmware or interrupt entry produces it.

The `02e558d` clean library and fresh boot gate additionally rejected 12
interrupt-region mutations, 8 call-site mutations, 9 function mutations and
4 token/peer mutations. See `boot-refinement.yjmIGBgk/interrupt.log`. The
`1874f9f` first-interrupt metadata proof, 492-job build and saved-register
regression passed separately against that fresh ELF. The new handler projects
classification and assumes hook contracts, not a full x86 trap refinement.

`0661464` passed a separate detached boot refinement run, including ten
paired ring-3 boots, the IDT-to-dispatch proof audit and 48 independent Lean
mutation controls (15 IDT-specific). Log: `boot-refinement.UwWXPy7y/idt.log`.
The projected IDT installation covers timer, yield and exit, not boot-time
instruction execution, task register installation or delivery faults.

`0458943` passed the 498-job library build and a detached fresh boot gate.
The accepted task descriptor and resume prefix now supply both jobs' RSP0
values, including byte-store readback through first IDT delivery. The gate
passed 10 ring-3 boots and rejected 68 mutations, including 20 new TSS/resume
controls. Log: `boot-refinement.oVIof3Wj/tss.log`. This models successful
installation, not full privileged instruction execution or delivery faults.

The gate covers the native dispatcher wrapper, linked call-site bytes, eight
call-site mutations, native polling progress, wrapped synthesis competitors,
literal byte translations and mixed stores with peer equality, and fresh
paired-image admission. It also exercises the actual RV64 trailing-input
rejection and the shared host malformed-prefix checks.
The guarded compiler reproduces itself in 26,240 Form-image bytes, matching
its native-seed output and the Lean reference. This is not native ELF
self-reproduction. The exact compiler SHA-256 is in `bootstrap/compiler.sha256`.

## Original acceptance still required

| Priority | Closed seams in this iteration | Remaining original acceptance |
| --- | --- | --- |
| M5 | SC two-PC mover serialization, stuttering progress and shortest compiled races. SysV wrapper histories, two-slot interference, exact second-retirement stop, admitted CALL and result branch | Derive native entry, ABI, interrupt, initialization and interference premises from the whole deployed execution, including the transitions between wrapped calls. Enforce complete release coverage |
| M6 | Certified component grammar discovery, safe pruning, workload costs, production dispatcher and allocator object-byte checks, same-state 73 vs 87 byte dispatcher comparison and two-instruction advantage | Independently reviewed and approved real release profile; exact deployed whole bytes with prefix memory safety, setup/boundary costs, faithful reference and competitor scope. No profile is approved merely by this gate |
| M4 | Minimal scan-passing load-guard insertion for fixed threads, coherent native-prefix observations, immutable static-PC source loops, separately retired native TEST/Jcc, fair two-CPU publication and tight five-reader-retirement bound after publication | General allocated native CFG/byte lowering and optimized Rust atomic mappings, implementation progress beyond the polling contract, full hardware-model correspondence. Retain Loom/Shuttle |
| M2 | Separate real four-level boot roots and preemption tests; live normalized table/PSC/TLB proofs and literal byte A/D updates, mixed private byte stores and flushing root switches; low-user native allocator paths; encoded trap-envelope and linked byte-slice checks | Literal byte-addressed loader/CPU/cache refinement, compiled boot/trap/context procedures instead of handwritten assembly, full native isolation/cost composition, general scheduler/flush policy and real block/virtio/DMA driver integration |
| M1 | Sys source validation and code generation, full native self-build twice without Lean or a host parser, conditional native reproduction theorem and executable reference checks | Discharge general finite-word and access safety, verify host/loader and physical execution assumptions, and finish production high-water and I/O contracts |

The cache proofs explicitly distinguish normalized table-word addresses
`base + index` from literal byte table cells `base + 8*index`. The user data
translation proofs also require evaluated addresses below the model's direct-map
boundary. Neither assumption can be silently erased when claiming full native
kernel isolation.

Detailed contracts and executable commands are in `M1-ACCEPTANCE.md`,
`M4-ACCEPTANCE.md`, `M4-PREFIX.md`, `M4-NATIVE-CONTROL.md`,
`M5-ACCEPTANCE.md`, `M5-NATIVE-EXECUTION.md`, `M2-CACHE-WALK.md`,
`M2-CARVE-LOW.md`, `M2-TRAP-LOWERING.md`, and `RUNTIME-RELEASE.md`.
