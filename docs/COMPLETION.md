# Form completion checklist

This is the remaining work against `MILESTONES.md` and `RUNTIME-RELEASE.md`, not a list of features missing entirely. A partial proof, test fixture or development gate does not close a row. Check a row only when it is on the normal path, the stated contract covers its intended scope and a reproducible evidence reference is recorded. IDs here match the live work queue, not subsection numbers in older docs.

See `PRIORITY-ACCEPTANCE.md` for the verified baseline. Work in M5, M6, M4, M2, M1 priority order, with M3 integration and release verification alongside them. No change to an independent approval or policy pin is implied.

### How to verify progress

- Build and run `scripts/check-five-priorities.sh` in a clean checkout, with `FRAMEKERNEL` set explicitly. Compare the start/end snapshots. This does not approve a release.
- For paired admission, run `scripts/check-boot-refinement.sh`. It creates a new ELF, checks the registered global inventory and exercises mutations, cache and native proof roots. See [M5 execution](M5-NATIVE-EXECUTION.md).
- For separate integration evidence, use [M3 acceptance](M3-ACCEPTANCE.md). For release controls use `python3 scripts/test-runtime-release.py` and `python3 scripts/test-runtime-publish.py` with the pinned toolchain. Independent review is required by [the release contract](RUNTIME-RELEASE.md).

## M5: Architecture and implementation

### First priority: review the paired kernel architecture

Before tuning another implementation, check whether the architecture itself can
avoid the work. Use the following proof order for each proposed change. The
references point to existing acceptance tasks, not a separate release path.

- [ ] **Safety (M5.3–5.6):** Specify observable service behavior independently of slot addresses and `BootDispatch.pick`. Prove isolation, quota ownership and no resurrection across every reachable prefix, including preemption, faults and reset.
- [ ] **Progress (M5.7):** State interrupt delivery and workload assumptions. Prove a live tenant reaches service, not just that it wins a dispatch if another dispatch occurs. Keep dispatch counts separate from elapsed time.
- [ ] **Lower bounds (M2.12, M6.3):** Fix a workload, environment and competitor class. **Partial:** `BootProgress.Execution.tight_wait` attains the one-dispatch lower bound for two live tenants, one selection per dispatch and a history containing the next dispatch. `scripts/BootProgress.lean` checks a retirement witness and audits the axioms. Then bound compulsory communication, memory traffic and context switches per completed request. For each bound, exhibit an attaining design or record the gap.
- [ ] **Architecture selection (M6.1, M6.5–6):** Compare scheduling and state-sharing policies under the same safety and progress obligations. Prove the Pareto frontier for the declared class, including boundary costs. Choosing `forward` over `reload` compares two implementations of one policy, not two policies.
- [ ] **Refinement (M5.9, M6.4):** Show that the admitted image implements the chosen policy and preserves its claimed bounds, accounting for assembly, interrupts and external assumptions. Replay counterexamples against the deployed path (M5.8).

### Implementation and evidence

- [x] M5.1 Inventory architecture-to-binary coverage and unregistered entry points. [Inventory](ARCHITECTURE-COVERAGE.md), `873996e`.
- [ ] M5.2 Expose architecture contracts as first-class Form source constructs with checked lowering.
- [ ] M5.3 Compose whole traces across preemption, shared interference, stuttering and synchronization.
- [ ] M5.4 Derive resumed guest translations and payload preservation for both tenants. **Partial:** `4103b16` and `766e845` derive both tenants’ payloads, hits and bounded responses under the normalized switch policy. Continuous deployed switch/refill remains open.
- [ ] M5.5 Verify trace and end_service hook effects, reset order and quota ownership. **Fixed paired case:** the [terminal observer](SERVICE-OBSERVERS.md#what-the-paired-terminal-log-reveals) (`cc7e43a`) gives the exact read/write order, both accounts and private-byte erasure at successful OUT. This does not cover every interrupted or refused attempt.
- [ ] M5.6 Connect actual interrupt, context switch, resume, completion and terminal histories. **Fixed paired case:** [Online.execute](SERVICE-PROOFS.md#original-paired-template-to-exact-host-release) (`45f8ef6`) connects the original ELF, four switches, synchronous interrupts, both paid exits and first debug OUT under one budget. Continuous physical fetch, faults and asynchronous delivery remain open.
- [ ] M5.7 Prove scheduling progress under explicit hardware fairness and workload bounds.
- [ ] M5.8 Replay shortest counterexamples for deployed components and regressions.
- [ ] M5.9 Require complete certificate coverage of reachable code and external assumptions. **Partial:** `583d9eb` and `0cfc9c9` require all nine paired function contracts and check ELF exports. Assembly, indirect control flow and release-wide enforcement remain open.

## M6: Production synthesis

- [ ] M6.1 Apply synthesis beyond dispatcher and allocator to scheduler, isolation and service paths.
- [ ] M6.2 Prove workload correctness with interference and device costs.
- [ ] M6.3 Account for setup, wrappers, allocations, copies and all boundary effects.
- [ ] M6.4 Prove memory safety at every prefix including failed attempts and competitors.
- [ ] M6.5 Establish reference fidelity and complete competitor scope for each production profile.
- [ ] M6.6 Prove whole-artifact Pareto, safety-zero-cost and requested runtime bounds.
- [ ] M6.7 Obtain independent production profile review and approval before publishing. **Partial:** [AVX2 leaf technical review](AVX2-VERTICAL-REVIEW.md), `ab69256`. The authority has not approved or registered this proposal.

## M4: Hardware concurrency

- [ ] M4.1 Generalize allocated native control flow and branch/flag simulation. **Partial:** `edd8ced` and `bfde4a5` cover fixed homes and guarded word traces. Arbitrary allocated CFGs, spills and dynamic pointers are not covered.
- [ ] M4.2 Connect register allocation, address rebasing and emitted bytes to TSO effects. **Partial:** `772272a` verifies GP-relative setup, `b2f4e1d` confines accesses and FIFO publication and `4696dda` handles intervening outside writes. `cf9f586` confines addresses under arbitrary shared-cell writes. `6e6831c`, `5754106`, `a527032` and `15a0e0b` carry guarded, allocated and GP-relative traces with foreign writes to any cell back to source traces, with drained, decoded loads. See [model scope](M4-NATIVE-CONTROL.md). `X64TsoCfgGp` adds the production `lea T,[GP+8*a]` lowering for runtime-computed addresses in static CFGs, under foreign writes. `X64TsoCfgGpFence` composes it with fence placement and byte admission (drained FIFO and decoded MOV at every native load), and `X64TsoCfgGpAlloc` adds fixed-home allocation with a trace back to the original source. Homes admit ADD, and `Alloc.safe_lift` reduces the numeric obligation to the original source. Spills remain open.
- [x] M4.3 Verify automatic fence placement on supported CFG loops and joins. **Static Control model:** `41bc8f8` proves ordinary-load FIFO safety. `1d42c69` proves trace refinement. `d174674` and `7354f22` transfer trace and load safety to the direct-cell native model. Allocation, rebasing and SC equivalence remain separate.
- [ ] M4.4 Transfer optimized Rust atomic and synchronization mappings to linked machine paths.
- [ ] M4.5 Extend progress to production locks, queues, wakeups and TLB shootdowns.
- [ ] M4.6 Cover memory widths, alignment, cacheability and device-ordering boundaries.
- [ ] M4.7 Resolve or bound the herd CAS discrepancy and retain Loom/Shuttle differential checks.

## M2: Bootable kernel

- [ ] M2.1 Verify ELF loading, relocation, instruction fetch and decoding against deployed bytes.
- [ ] M2.2 Refine CPU, byte memory, paging and cache transitions including faults and invalidation.
- [ ] M2.3 Compile boot, trap, context switch and privilege procedures from Sys.
- [ ] M2.4 Connect device MMIO, CSR and port operations to checked lowering.
- [ ] M2.5 Verify allocator, process and tenant tables and resource ownership in the running kernel.
- [ ] M2.6 Implement general scheduling, PCID and cross-tenant flush policy.
- [ ] M2.7 Compose snapshots, freeze/thaw/fork and reclamation with isolation and costs.
- [ ] M2.8 Integrate timer and console drivers with boot, interrupt and failure semantics.
- [ ] M2.9 Implement block/virtio storage and DMA containment with device models.
- [ ] M2.10 Verify syscall and tenant interfaces, quotas, cancellation, reset and recovery.
- [ ] M2.11 Carry two-tier isolation and noninterference through the complete binary.
- [ ] M2.12 Prove exact resource costs and lower bounds with a complete assumption ledger.
- [ ] M2.13 Calibrate and validate costs in VM and supported hardware environments.
- [ ] M2.14 Cross-check and transition the Rust reference without retiring checks prematurely.

## M1: Self-hosting

[Self-hosted Form workflow and proof scope](FORM-SELFHOST.md) and the
[independent Lean fixed point](M1-FIXED-POINT.md), `9024131`.
For the remaining compiler, checker and execution obligations, use the
[toolchain correctness checklist](TOOLCHAIN-CORRECTNESS.md). Byte equality
alone does not discharge any of these obligations.

- [x] M1.1 Move total prefix and raw-record validation into the production Sys compiler. `Validated.check_spec`.
- [x] M1.2 Prove all-input parser, AST and Form code generation agreement including malformed bytes. `NativeBootstrap.agreement` on framed input, `load_text` for byte ingress.
- [x] M1.3 Enforce finite-word arithmetic, input/output bounds and production stack high water for self-compilation. `self_safe` covers the entire compiler. `compile_file` covers ordinary, fitting programs. UART exclusion is still separately tested.
- [ ] M1.4 Verify strings, file I/O, artifact publication and error preservation. `machine_extract` covers corresponding RAM. `checked_exact` and `checked_reboot` cover arbitrary candidates against the pinned seed through modeled publication and reboot. The [Form handoff](FORM-HANDOFF.md) proves a conditional reboot and failure preservation. The [Form file implementation](FORM-HOST.md), OS and [independent reference adapter](M1-IO.md) remain trusted.
- [ ] M1.5 Prove native instruction encoding, relocation, ELF, execution and compiler runtime chain. `self_hosted` proves both complete generations through monitor report and shutdown request without a trace premise. The separate [Form ELF execution proof](FORM-ELF-EXEC.md) covers scalar execution after reload under arithmetic, placement, synchronization and capacity premises. Physical hardware, trap delivery and device responses remain outside the model.
- [x] M1.6 Rebuild native compiler ELF byte-identically through two self-hosted generations. `./form --bootstrap NEW_DIRECTORY` also reproduces the Linux host and Form ISA images. See `two_native_generations` for the RV64 model.
- [x] M1.7 Remove Lean generation and external parser dependence from normal builds. `scripts/check-lean-free.py` checks a script-free kit with empty `PATH`.
- [x] M1.8 Audit all reachable proof roots and reproducible seed provenance. `./form --audit` checks native roots. `scripts/bootstrap.sh --check-reference` independently rebuilds the seed and runs `scripts/NativeAudit.lean`.

## M3: Framekernel integration

- [x] M3.1 Reconcile framekernel co-development and HAL substitution coverage. [HAL audit](M3-ACCEPTANCE.md), `a7c6840`.
- [ ] M3.2 Prove SysV, UEFI, object, linker and generated Rust/Verus contract correspondence.
- [ ] M3.3 Verify deployed frame copy/zero, PTE, faulting user copy and device leaves.
- [ ] M3.4 Run native differential, boot, SMP, snapshot and hardware calibration checks.
- [ ] M3.5 Measure remaining Miri/Kani reliance and check-time changes before migration.

## Release: Acceptance and release

- [x] Release.1 Integrate clean build, proof, mutation, boot, concurrency and bootstrap gates. [Clean run](PRIORITY-ACCEPTANCE.md), `abac2ff`. This is a development gate, not authorization to release.
- [ ] Release.2 Pin environment, toolchains, hardware assumptions and reproducible artifact hashes.
- [ ] Release.3 Verify authenticated service lifecycle and operational recovery against the release scope.
- [ ] Release.4 Test fail-closed release publication and archive independently reviewed evidence. **Partial:** isolated toy refusal and publication controls passed. Production review is open.
- [ ] Release.5 Reconcile all acceptance rows, documentation and unresolved limitations.
