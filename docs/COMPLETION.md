# Form completion checklist

Close an ID only for the named scope on the normal path, with reproducible
evidence. A model theorem is not a measurement, a test is not a proof, and
neither authorizes release. Work in M5, M6, M4, M2, M1 order with M3 and
release checks alongside. These are the work queue IDs, not old plan numbers.

## Reproduce the development gates

Use clean, trusted Form and Framekernel checkouts on Linux x86-64. Record both
revisions and tool versions. Use the pinned Lean/Lake, Bash, Python 3, GNU
coreutils and binutils, cc, Clang with RV64 and LLD, system QEMU for x86-64
and RISC-V, the [paired host facilities](SERVERLESS.md) and [M4 tools](M4-RUST-ATOMICS.md).
Choose an absolute kernel path and a report directory outside both trees.

```bash
export FRAMEKERNEL=/absolute/path/to/rust-kernel
scripts/check-five-priorities.sh "$(mktemp -d)"
```

The [driver](../scripts/check-five-priorities.sh) builds `FormLang`, then runs
architecture, synthesis/boot, concurrency, kernel and bootstrap checks serially.
Require zero exits in `results.tsv` and identical `start.txt` and `end.txt` in
the printed report. Snapshots cover Form working files, not the external kernel,
caches or tools. `b2f4e1d` passed a clean run of its gates. Recheck the revision
being evaluated, including the separate M3, file-specific SERVICE and release
checks below.

## M5: Architecture and implementation

[Architecture coverage and checks](ARCHITECTURE-COVERAGE.md). Specify observable
service independently of slot addresses and `BootDispatch.pick`. Prove safety
and progress before comparing policies or optimizing an implementation.

- [x] M5.1 Inventory generated contracts, linked bytes and assembly gaps (`873996e`, `583d9eb`, `0cfc9c9`).
- [ ] M5.2 Expose architecture contracts in Form source with checked lowering.
  - [x] [Independently approved system profiles](RESIDENT.md#what-the-builder-requires):
    require an ordered peer set, checked behavior and a named law per module
    for the supervisor, its builder and Binder, the paired launcher, tenant,
    stock FIP and EFI entry. Repinning the sources cannot approve a new rule.
    Coverage of a module is not completeness of the intended specification.
  - [x] [Program budgets](FORM-LANGUAGE.md#set-one-budget-for-different-paths):
    prove one five-component `Within` bound for all initial states and
    [every successful prefix](../FormLang/ProgramVisitBound.form). Recover
    the exact bill on the same image for [machine transfer](MACHINE-PROOFS.md#costed-program-transfer).
    This does not cover faulting attempts, scheduling or hardware cycles.
  - [x] [Derived prefix accounting](FORM-LANGUAGE.md#read-a-checked-model-07):
    link the result, price, operand uses, traffic and chosen live measure to
    a single execution. Failed attempts are distinct from successful work.
    The [system proof](../FormLang/SystemAccount.form) includes fault and
    interrupt steps under the supplied transition rules. A settled dependency
    charge requires zero cuts, not a promise of future progress.
  - [x] [Ordinary x86-64 system lowering](FORM-COMPILER.md#from-a-system-statement-to-a-work-graph):
    drive assembly operations and instruction pricing from the same Form
    recipes. Require action laws and generate ordinary instructions from
    the plan plus addressing and literal fields. This step does not prove
    source resolution, the ABI or correspondence to a physical ISA.
  - [x] [SERVICE reset](FORM-MATH.md#reset-a-range-of-words): require a Form
    proof of termination, memory and register effects and exact cost for
    the emitted ISA. The [288-byte component proof](RUNTIME-RELEASE.md#what-the-kernel-reset-proof-covers) also covers decoded store attempts and the dirty-range single-word store minimum. Other leaves and general native lowering remain open.
- [ ] M5.3 Compose traces across preemption, interference, stuttering and synchronization.
- [ ] M5.4 Derive both guests' resumed translations and payloads continuously, beyond the explicit switch/refill model.
- [ ] M5.5 Prove trace, reset, quota ownership and no resurrection at every prefix, including faults and refusals.
- [ ] M5.6 Connect interrupt, switch, resume and terminal histories beyond the [fixed synchronous pair](SERVICE-PROOFS.md). See [resident reply and transmit assumptions](RESIDENT.md#live-answer-and-packed-slot-clearing).
- [ ] M5.7 Derive service progress under stated delivery, fairness and workload bounds. Waiting one dispatch assumes another occurs.
- [ ] M5.8 Replay shortest counterexamples against deployed components and retain regressions.
- [ ] M5.9 Require certificates for all reachable code, indirect edges and external assumptions in the final artifact.
- [x] M5.10 Check [linked resident printing](RESIDENT.md#verify-the-linked-supervisor)
  in Form. The [normal build](../scripts/kprint/check.sh) checks the actual
  four callers, all ten origins and their file-backed traces before publication.
  The [controls](../scripts/kprint/test_print.py) prove refusals separately
  from the full-image pin. The legacy print executable is retired.

## M6: Production synthesis

[Selection and costs](ARCHITECTURE-COVERAGE.md#compare-designs). Fix the environment,
workload, safety and progress obligations before selecting competitors. For each
lower bound, exhibit an attaining design or report the gap.

- [ ] M6.1 Compare scheduling and state-sharing policies across scheduler, isolation and service paths.
- [ ] M6.2 Prove workload correctness with interference and devices.
- [ ] M6.3 Include setup, wrappers, allocation, copies, communication, traffic and context switches.
- [ ] M6.4 Prove prefix memory safety for failed attempts and competitors too.
  - [x] [Linked supervisor print path](RESIDENT.md#verify-the-linked-supervisor):
    derive the literal and prove frame access validity in the four-caller
    effect model. Under the private-frame ABI and stable grants the printer
    covers data and implicit stack attempts and attains the per-input byte-probe
    lower bound even against unsafe readers. This excludes unrelated pointer
    accesses and is not whole-artifact runtime or general allocation safety.
  - [x] [Aligned user-copy leaf](M2-CACHE.md#check-a-linked-faulting-user-copy):
    attain the pointwise word-probe bound on every frozen partial view,
    including an attempted read of the first missing word. This does not bound
    competitors with page metadata or prove fastest execution.
- [ ] M6.5 Establish reference fidelity and complete competitor coverage per release spec.
- [ ] M6.6 Transfer Pareto, zero safety overhead and requested runtime bounds to the deployed artifact.
- [ ] M6.7 Obtain independent production approval of the whole deployed system.
  - [x] Register [specs for exact component images](RUNTIME-RELEASE.md), including the inline and callable AVX2 updates. The [historical leaf review](LEVENSHTEIN-RELEASE.md#technical-review) is not the authority for publication.

## M4: Hardware concurrency

[TSO, Rust and native checks](M4-RUST-ATOMICS.md) and [leaf reclamation](M4-RECLAIM.md).

- [ ] M4.1 Generalize allocated CFG, branch and flag simulation beyond supported static images.
- [ ] M4.2 Complete allocation, address and emitted-byte transfer to TSO.
  - [x] [Allocated GP traces](../FormLang/Backend/X64TsoCfgGpMemory.lean):
    decoded byte-PC execution, aligned full-width MOVs and earlier FIFO store
    provenance. With checked bounds and a stable grant,
    [GP authority](M4-RUST-ATOMICS.md#authorize-gp-data-attempts-before-retirement)
    covers attempted MOVs and FIFO publication before they succeed. Spills,
    mixed widths and general linked execution remain open.
- [x] M4.3 Verify automatic fences through loops and joins for supported static CFGs (`Control.Fence.place_safe`, `trace`).
- [ ] M4.4 Transfer optimized Rust synchronization to linked code beyond selected projections.
- [ ] M4.5 Extend progress to production locks, queues, wakeups and shootdowns.
- [ ] M4.6 Cover widths, alignment, cacheability and device ordering.
- [ ] M4.7 Resolve or bound the herd CAS discrepancy. Retain Loom and Shuttle.

## M2: Bootable kernel

[Boot and memory checks](M2-CACHE.md) target components of the [two-tier contract](THEOREM.md).
The [Linux application supervisor](RESIDENT.md#linux-applications) boots and
runs [workstation applications](RESIDENT.md#what-runs-and-what-is-checked)
and [matched benchmarks](RESIDENT.md#compare-this-workload). This is execution
evidence, not an extension of the fixed resident witness to arbitrary programs.

The [machine proofs](MACHINE-PROOFS.md) concern the supervisor `form-kernel.elf`,
not the fixed service image `resident.elf`. The [full gate](../scripts/check-resident.sh)
checks the linked translation. Form derives a conditional stack bound on
protected paths from the checked handoff and separate scan and service
bounds on completed scheduler passes. This does not establish unconditional
fairness, process isolation or execution on raw hardware.

Neither the single-vCPU model proofs nor these tests discharge the whole-machine
requirements below.

- [ ] M2.1 Verify deployed ELF loading, relocation, fetch and decode.
  - [x] [Loaded stack accounting](MACHINE-PROOFS.md#paying-for-nested-calls):
    connect the actual entry book to the stack and price proofs in the final
    application, deriving the bound at each granted step under the local
    dispatch, ownership, arithmetic, memory and ranking premises. Showing that
    every real reachable transition meets those premises remains open.
  - [x] [Supervisor translation validation](RESIDENT.md#verify-the-linked-supervisor):
    check all ordinary bodies and calls against the link in the development gate,
    enforce the pin in the host build and check dynamic fetch for the print path.
    In the four decoded calling procedures, every reached print argument has
    an earlier LEA, save and reload on the same path in the caller model.
  - [x] Require the [linked work and image checks](MACHINE-PROOFS.md#linked-work-evidence)
    before publishing the supervisor, host, FIP and tenant. Form checks
    the encoded text and accounting for arbitrary surrounding code. ELF
    extraction, raw behavior and the actual devices are not thereby proved.
  - [x] Require [independent guest and builder contracts](RESIDENT.md#what-the-builder-requires)
    and preserve the protected image on every granted dispatcher prefix.
    [Two histories](../scripts/kernel/machine/RefineAgreement.form) agree on the protected bytes under
    the same image and handoff assumptions. Idle and denied offers are not
    successful steps; full progress needs a separate readiness proof.
  - [x] [Installed supervisor](OS-PROOF.md): reconstruct the emitted image
    and frame charges from RAM without a per-site table. Reach the first
    compiled argument spill from the modeled loader under the reset port
    with interrupts off. Hardware loader and ISA refinement remain open.
  - [x] [Launcher handoff](OS-PROOF.md#from-the-launcher-to-the-first-guest-access):
    on the linked launcher at the successful profile cut, derive all four
    transfers and the guest RAM used by reset, entry and access histories.
    Host setup, validation, faulting raw instructions and real hardware
    are not covered by this application.
- [ ] M2.2 Compose CPU, byte RAM, paging, caches, faults and invalidation.
  - [x] [One physical store](OS-PROOF.md#what-happens-when-two-addresses-refer-to-the-same-byte):
    compose current physical translation, per-byte authority, duplicate
    destinations, denial and the linked meter. Carry physical tables,
    interrupt gates and stack readbacks through the first compiled spill.
    This uses pre-issue translation and is not a TLB or hardware model.
  - [x] [Fresh kernel walks](OS-PROOF.md#when-does-the-physical-translation-proof-stop):
    walk both kernel windows from the root and physical bytes, prove
    effective permissions and linked text fetch after one or two spills,
    and locate first denial or loss of the installed layout. For a table
    mismatch identify a changed byte and its last writer. This is not an
    invalidation, accessed/dirty-bit or fault-delivery theorem.
  - [x] [User translation cache](OS-PROOF.md#can-a-retained-translation-change-an-issue):
    replay the cold, non-global data cache to the first effective mismatch
    within the paging cut. Connect both installed invalidation sites,
    earlier fills, last physical writers and demand miss costs. Not a
    proof of universal coherence, PCID, fault delivery or remote flushes.
  - [x] [Coherent data engines](OS-PROOF.md#when-can-the-cached-processor-run-without-a-comparison-oracle):
    prove fresh execution for selective and blind invalidation, order
    their miss costs, and relate the blind observations across loaded
    starts. Transfer the guarded ledger to cached rights up to the
    paging cut. Hardware invalidations and external writers remain open.
- [ ] M2.3 Compile boot, trap, context and privilege procedures from Sys.
- [ ] M2.4 Connect MMIO, CSR and port operations to checked lowering.
- [ ] M2.5 Verify live allocator, process and tenant tables and resource ownership.
  - [x] [Allocator on the refill path](OS-PROOF.md#what-the-compiled-buffer-guard-proves):
    prove the emitted page pop or cursor bump, ordinary OOM, page zeroing,
    frame restoration and source result on valid input. This is not a
    proof of freshness, global validity or reclamation.
- [ ] M2.6 Implement general scheduling, PCID and cross-tenant flush policy.
  - [x] [Cached time slices](OS-PROOF.md#what-remains-after-a-cached-time-slice):
    prove arbitrary finite dispatch against the linked ledger, identify
    residual RAM by the last selecting owner, and show isolated observations
    and exact per-owner bills for the same budget sequence. Instantiate the
    first slice from launcher RAM. The controller starts cold at switches;
    physical scheduling, PCID and bank correspondence remain open.
  - [x] [One supervisor scheduling pass](MACHINE-PROOFS.md#one-supervisor-scheduling-pass):
    prove 1–256 distinct slot visits and full coverage before idle over
    the five actual cuts. Check the linked direct transfers at publication.
  - [x] Connect the entry to the first pass, exclude idle for a persistently
    eligible in-range target, and [prove service](../scripts/kernel/access/SweepSeries.form)
    over 256 probes with continuous cursor transfer.
  - [x] [Derive the cursor](../scripts/kernel/access/CursorChain.form) for a
    stable unpaired task table via lookup, restore, re-entry and handoff.
    Check the linked helper transfers and a constructive 256-pass rotation.
    This assumes a nonwrapping table and ownership of the projected field.
    Callback progress, activation delivery and continuity across bank switches
    remain open.
- [ ] M2.7 Compose snapshot, freeze/thaw/fork and reclamation with isolation and costs.
- [ ] M2.8 Integrate timer and console drivers with boot, interrupts and failures.
- [ ] M2.9 Implement block/virtio storage and model DMA containment.
- [ ] M2.10 Verify syscall and tenant interfaces, quotas, cancellation, reset and recovery.
  - [x] [Compiled buffer guard](OS-PROOF.md#what-the-compiled-buffer-guard-proves):
    link the mode and length decisions, both pgLimit exits, and the stored
    end to the exact interval law. Check the whole page loop including the
    non-creating walk, both indirect reads and the refill policy through
    allocation, PTE write and invalidation. A reached malformed allocator
    input is an explicit alternative to return. Per-byte success witnesses
    do not establish the lifetime of every subsequent access.
  - [x] [Every reached guard entry](OS-PROOF.md#what-happens-at-a-reached-guard-entry):
    lift the outcome to the RAM-fetch history from the modeled loader,
    classify a malformed ABI or an earlier text change, and bound all
    operands through the reported endpoint. This does not discharge
    the alias model or the global allocator invariant.
  - [x] [Every linked direct guard call](OS-PROOF.md#from-a-direct-call-to-a-later-access):
    verify the three argument instructions, physical call and saved return
    word on the measured image. Prove the first exit, result spill and
    current grant or least denied byte at any later horizon after nonempty
    success. This does not show every syscall use respects the verdict.
  - [x] [Issued operands](OS-PROOF.md#the-issued-operation-after-a-check):
    follow each measured result consumer, including delayed comparisons,
    the root switch and forwarding. Classify both actual sides of every
    later issue against a nonempty success and current permissions. This
    does not prove all unrestricted uses are authorized.
  - [x] [Physical access history](OS-PROOF.md#can-a-physical-access-be-traced-to-a-compiled-check):
    check both operand spans against earlier calls, measured loads and
    continuing translations. Find the first refusal, account for aliases
    and prove arbitrary byte-set preservation up to a proposed write
    or refusal. The stricter screen is not a policy enforced by the ELF.
- [ ] M2.11 Carry both isolation tiers and noninterference through the whole binary.
  - [x] [Guarded two-run theorem](MACHINE-PROOFS.md#what-the-guarded-two-run-result-assumes):
    preserve public observations and modeled charges on every prefix, under
    the explicit read, raw and interrupt contracts. Keep the straddling-read
    counterexample. The actual enforcement of these contracts remains open.
  - [x] [Erased execution](OS-PROOF.md#what-follows-without-a-successful-run-assumption):
    compute and prove the least failed request, equality of both runs up to
    that boundary and live grants on every preceding transfer. This does
    not prove that all possible executions avoid refusal.
  - [x] [Shared physical store](OS-PROOF.md#which-interleavings-are-covered):
    project each owner's history and charges to its solo run for any
    schedule, identify the first refused offer and derive two successful
    interleaved entries from the linked reset. This switch law is not a
    proof of the bank launcher, its devices or its wall-clock timing.
- [ ] M2.12 Prove exact costs and lower bounds with a complete assumption ledger.
  - [x] [Saved-byte price](../scripts/kernel/access/NeedleFloor.form):
    prove exact per-offer replay writes and a pass minimum among correct,
    fixed-count, single-byte update schedules on the same initial stores.
    Other competitors and hardware costs remain open.
- [ ] M2.13 Calibrate and validate in VMs and on supported hardware.
- [ ] M2.14 Cross-check the Rust reference before any transition.

## M1: Self-hosting

[Form workflow](FORM-HOST.md#reproduce-a-checkout) and [C/K/F/E acceptance and Lean reference](M1-IO.md).

- [x] M1.1 Validate prefixes and raw records in Sys (`Validated.check_spec`).
- [x] M1.2 Match parsing and Form generation or rejection on framed bytes (`load_text`, `agreement`).
- [x] M1.3 Bound arithmetic, buffers and stack. Exclude UART on compiler paths (`protected_all`, `protected_ram`).
- [ ] M1.4 Verify production strings, snapshots, publication and failure preservation beyond the host protocol.
  - [x] Ordinary ELF command: argv and mounted read bytes, mode-3 publication,
    close and cleanup histories. The public name is unchanged until successful
    rename under the [local storage contract](M1-IO.md#io-and-execution).
  - [ ] Extend the process result to other CLI and publication modes. Justify
    deployed path, descriptor, snapshot and syscall behavior against the contract.
- [ ] M1.5 Connect encoding, ELF and runtime through the actual host and target beyond the scalar machine contracts.
  - [x] [RV64 boundary encodings](FORM-COMPILER.md#check-rv64-boundary-encodings):
    prove a tight eight-word constant limit, check B/J field placement and
    verify two linked ELF layouts with short and expanded displacements.
  - [x] [Closed head conversion](FORM-KERNEL.md#closed-constructor-comparisons):
    bind control-flow confinement and fallback restoration to the actual
    rebuilt checker. Prove that both entries must pass the guard on the
    same walk before returning success. Full reduction and heap refinement
    remain open.
  - [x] [Symbolic Sort frames](FORM-KERNEL.md#symbolic-level-conversion):
    prove universal level comparison, declaration commit and previous-slot
    preservation in the block model. Check the native RV64 pool and globals
    against the model on acceptance and after malformed extensions.
  - [x] [Symbolic interning](FORM-KERNEL.md#symbolic-level-ram-refinement):
    prove exact local fuel, lookup and append, rejection and preservation in
    word RAM. Compare full-pool hits and misses and last-word differences
    on RV64. Instruction-level checker refinement remains open.
  - [x] [Ordinary Linux execution](M1-IO.md#ordinary-linux-command) through the
    actual proof and file calls to installed scalar/RVV bytes and their cold,
    live-RAM consumers. Rejection and incomplete measurement are distinct.
  - [ ] Discharge or enforce the remaining guest measurement conditions. Establish
    deployed reset, translation/coherence, fault and device behavior, including
    partial vector faults and real delivery. Authenticate the initial checkout
    and seed separately.
- [x] M1.6 Reproduce complete native compiler ELFs across two generations (`self_hosted`, bootstrap comparisons).
- [x] M1.7 Remove Lean and external parser dependencies from ordinary builds (`scripts/check-lean-free.py`).
- [x] M1.8 Audit native roots and independently rebuild the pinned seed (`./form --audit`, `scripts/bootstrap.sh --check-reference`). This does not authenticate the checkout.

## M5: Form end to end, retire Lean

Lean is frozen ([policy](../AGENTS.md#form-end-to-end-lean-is-frozen)). Every claim must be checked by Form alone.

- [x] M5.1 Freeze Lean: reject new or changed `.lean` files (`scripts/check-lean-frozen.py`, baseline `config/lean-frozen.sha256`).
- [ ] M5.2 Port every gate that calls `lake` to Form checks (M4, boot refinement, resident, serverless, service proofs, KVM, mailbox, release, TSO scripts).
  - [x] [Constant and branch checks](../scripts/check-native-encoding.py):
    replace the two legacy test roots in the native compiler gate. The
    separate translator differential and bootstrap cross-checks remain.
  - [x] [Native service stage](SERVICE-PROOFS.md#development-gate): check 40
    mappings against fresh kernel frames and preserve the reviewed prefixes
    of 17 statements. The rest of the 2,233-root inventory and legacy image
    obligations are not certified by this check.
- [ ] M5.3 Port the Lean library (`FormLang/**/*.lean`, `scripts/*.lean`, `Audit.lean`) to Form, adding the proving abilities Form lacks, and delete each ported file.
- [ ] M5.4 Remove `lakefile.toml`, `lean-toolchain` and `FormLang.lean` once the baseline is empty.

## M3: Framekernel integration

- [x] M3.1 Reconcile HAL substitutions with Framekernel's co-development inventory ([scoped audit](M2-CACHE.md#framekernel-handoff), `a7c6840`).
- [ ] M3.2 Prove SysV, UEFI, object, linker and generated Rust/Verus correspondence.
- [ ] M3.3 Verify deployed copy, zero, PTE, faulting user copy and device leaves.
  - [x] [Linked user-copy fixture](M2-CACHE.md#check-a-linked-faulting-user-copy):
    check the text and relocated read-fixup record, prove the copied bytes,
    exact first-fault recovery and pre-attempt bounds in a frozen walk model.
    This is not a deployed HAL user-copy substitution or a trap-handler proof.
- [ ] M3.4 Run differential, boot, SMP, snapshot and hardware calibration checks.
- [ ] M3.5 Measure Miri/Kani coverage and check times before and after migration.

## Release: acceptance and publication

For any producing repository, **verified Form publication requires a
[proof that the final artifact implements its registered architecture](RUNTIME-RELEASE.md#architecture-correspondence)**.
Use `--build` or `--publish` for the complete boundary being promoted.
Passing the development gates below or validating a component is not a
release certificate for the system.

- [x] Release.1 Integrate clean build, proof, mutation, boot, concurrency and bootstrap gates (`abac2ff`).
- [ ] Release.2 Pin tools, environment, hardware assumptions and reproducible hashes.
- [ ] Release.3 Verify authenticated service lifecycle and operational recovery.
- [ ] Release.4 Exercise fail-closed publication and archive independently reviewed production evidence.
- [ ] Release.5 Reconcile all acceptance IDs, documentation and remaining limitations.

Run `bash scripts/check-release.sh` for the [native release matrix](RUNTIME-RELEASE.md#reproduce-the-release-checks).
The [registry](../config/runtime-policies.json) covers toy copy, Form ISA sum
and doubling, RV64 copy and zero, and two AVX2 update specs. Each is a
proof about exact bytes under its own [contract](RUNTIME-RELEASE.md), not
an approval of the entire toolchain, service, kernel or physical platform.
