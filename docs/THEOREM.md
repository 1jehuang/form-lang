# What is proved about the two-tier multi-tenant kernel

This page explains in plain language what the Lean development proves, what it
assumes, and which Lean name backs each claim. Everything listed here builds with
zero `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). See `Audit.lean`.

## The headline (capstone)

`FormLang.Tenancy.Capstone.capstone` (`FormLang/TenancyCapstone.lean`) says that for
the chosen kernel design:

1. **Whole kernel.** The hardware running the kernel (Linux loads/stores, side-door
   programs, snapshots, fork, share) shows each tenant exactly what the abstract
   kernel shows it, cycle costs included. The kernel is noninterfering (no tenant can
   learn anything about another tenant, including through timing). It is also
   cost-complete: anything a secure design can do, this one does at no extra cost.
   The hardware uses page coloring.
2. **TLB without flushes.** Evicting with kernel-owned lines under a dedicated kernel
   PCID is noninterfering with no flush at all.
3. **Spectre v1** (bounds-check bypass) is closed by masking indices into the
   caller's region.
4. **Spectre v2** (branch target injection) is closed by a per-tenant tagged BTB.
5. **Spectre v4** (store bypass) is closed by a per-tenant kernel scratch buffer.
6. **Several cores running at once** are noninterfering when tenants are pinned to
   distinct cores, the LLC is colored, the bus is time-sliced (TDMA), and no cache
   line is shared.

The theorem's arguments are the parameters: `n` (sets), `own` (address owner), `col`
(coloring) with `own a = col (a % n)`, `G`/`hG` (a grounded secure reference design),
`m` (initial memory), `K` and `k` (kernel PCID and lines, `k j % n = j`), `P` and `msk`
(masking into the caller's region), `cI`, `r`, `sd` (stall prices), and an injective
`pin`.

**Important caveat.** Today the capstone is a *conjunction*: items 2 to 6 are each
proved against their own small hardware model, and those models share only the
tenant type and the ownership map. Only item 1 runs through the full kernel link
(`TenancyLink2`). All six channels are composed into one machine (`TenancyMachine.machine`) with a single
theorem `machine_theorem`: the machine is NI, and its kernel tier refines Link2 and is
cost-complete. Each op drives exactly one channel and channel states are disjoint.

**Synchronous composition (`TenancyJointMachine.joint_theorem`).** In `JM` one joint
operation of a tenant runs on all six channels in the same step (kernel/colored
hierarchy, kernel-PCID eviction, v1 cache, BTB, store buffer, multicore L1/LLC/bus),
so a tenant change switches every channel at once. Its cost is the sum of the six
channel costs. `joint_theorem`: `JM` is NI with timing included, and cost-complete
relative to `JE` = (any grounded secure kernel design `G` with well-formed code,
flush-and-reload eviction `epre`, fencing with `fs ≥ 1`, IBPB, SSBD, same cores).
`joint_provides` states the price as the sum `0 + (0 + ...)` of per-channel prices,
via the generic `Joint.dprod_provides` (product price = π₁ + π₂).

**Seven components (`TenancyJointShared.jms_theorem`).** The coupled shared-state
machine below is the seventh component of the synchronous product: `JMS = dprod JM DSh`
is NI with timing included and cost-complete (price 0) relative to `JE` with a dedicated
coupled machine per tenant. Limits: CAS is excluded from `DSh` because the Design-level
`NI` cannot declassify the shared CAS sequence (`shared_ni` does). The coupled state is
not shared with the other six components' states. Its `coh` cost is dropped, which is
exact since it is 0 without CAS (`dsh_coh_zero`).

**Shared-state coupling (`TenancyShared`).** Here all structures live in one state and
feed each other inside a step: a TLB miss walks the page table, loading the PTE line
through the same cache (filling and possibly evicting it), then the data line goes
through the cache; a transient load runs the same translate-and-access path (it fills
TLB and cache, its result is dropped); a CAS on a shared line goes through the shared
LLC set and per-core L1 with write-invalidate coherence, visible as a coherence-miss
cost. Plain NI is false, with two machine-checked counterexamples: `cas_leaks` (another
tenant's CAS invalidates my L1 copy) and `pt_leaks` (uncolored page-table lines: another
tenant's walk warms my PTE line). Minimal fix: data and page-table lines colored to their
owner, shared lines in uncolored sets, transient loads masked into the caller's region,
and the **sequence of shared-line CAS operations is declassified** (stated leakage).
`shared_ni`: each tenant's view (results and all costs) depends only on its own ops and
the CAS sequence; `strict_ni`: plain NI on CAS-free traces. `shared_exact`: per-tenant
results and per-event costs are identical to a reference with a dedicated machine per
tenant and CAS broadcast to all copies, so `shared_cost_complete` holds at price 0 in
every resource. `fix_inhabited` shows the coloring hypotheses are satisfiable.

## Cheapest choices (Pareto)

`FormLang.Tenancy.Pareto.pareto`: for each channel, the chosen mitigation costs no
more than each proved-secure alternative.
- v1: masking (+1) beats a fence (+`fs`) iff `fs > 1`.
- v2: tagging (≤ 1) beats IBPB (`cI + 1`) and is no worse than retpoline (`r ≥ 1`).
- v4: the per-tenant buffer is cheaper than SSBD iff `sd > 0`.
- TLB: kernel-PCID eviction saves one instruction, `n - 1` TLB misses, and the flush
  compared with flush-based eviction.

The comparison covers only the listed alternatives. Additivity is now proved:
`Joint.dprod_provides` says that when each channel provides its alternative at price
`πᵢ`, the synchronous product provides the product at `Σ πᵢ`, and
`JointMachine.joint_provides` instantiates it over whole traces (not only single steps)
with every `πᵢ = 0`.

## Why the mitigations are needed (necessity)

| Claim | Lean name |
|---|---|
| A shared cache set must be flushed or touched by every secure switch | `SetHw.cache_reset_per_set`, `cache_price_lower` |
| Every shared PCID-tagged TLB set must be flushed or retagged | `SetHw.tlb_reset_per_set`, `tlb_price_lower` |
| Eviction without a TLB flush under the tenant's PCID leaks | `SetHw.tlb_evict_leaks` |
| LRU associativity alone leaks, so a flush is needed for any number of ways | `Lru.lru_leaks`, `lru_flush_necessary` |
| A shared LLC leaks across cores, and per-core flushes cannot help | `Cores.shared_llc_leaks` |
| With per-core flushes, coloring is necessary | `Cores.coloring_necessary` |
| Without flushes, core scheduling is necessary | `Cores.core_sched_necessary` |
| Bus contention leaks despite core scheduling and coloring | `Conc.contention_leaks` |
| A shared line leaks through coherence, even with TDMA | `Conc.coherence_leaks` |
| Any transient load of another tenant's address leaks | `Spec.mit_necessary`, `unmitigated_leaks` |
| A shared BTB leaks | `SpecV2.Btb.btb_leaks` |
| Store bypass leaks the previous caller's value | `SpecV2.Ssb.ssb_leaks` |

## Claim to Lean name

| Claim | Lean name | File |
|---|---|---|
| Hardware refines the full kernel (flush variant) | `Link2.hw_refines_kernel2`, `full_end_to_end` | `TenancyLink2.lean` |
| Hardware refines the full kernel (colored, restore excluded) | `Link2.colored_refines_kernel`, `colored_end_to_end` | `TenancyLink2Color.lean` |
| Linux tier link | `Link.hw_refines_kernel`, `set_end_to_end` | `TenancyLink.lean` |
| Flush-based switch is NI with exact cost | `SetHw.flush_ni`, `flush_cost_exact` | `TenancySet.lean` |
| Coloring is NI at price 0 | `SetHw.colored_ni`, `colored_price_zero` | `TenancySet.lean` |
| Eviction switch is NI with exact cost | `SetHw.evict_set_ni`, `estep` | `TenancySetMin.lean` |
| Kernel-PCID eviction, no flush, is NI with exact cost | `SetHw.kevict_ni`, `kstep` | `TenancySetEvict.lean` |
| Way partitioning is NI | `Lru.waypart_ni` | `TenancyLru.lean` |
| Core scheduling and coloring, or gang flushing, are NI | `Cores.pinned_colored_ni`, `gang_ni` | `TenancyCores.lean` |
| Concurrency with TDMA is NI | `Conc.tdma_ni` | `TenancyConc.lean` |
| Spectre v1 fence and its price | `Spec.fence_ni`, `fence_price` | `TenancySpec.lean` |
| Spectre v1 mitigations, all designs | `Spec.mit_ni`, `mask_ni`, `fence_ni'`, `mask_cheaper` | `TenancySpecMit.lean` |
| Spectre v2 and v4 mitigations | `SpecV2.Btb.*_ni`, `SpecV2.Ssb.ssbd_ni`, `perbuf_ni` | `TenancySpecV2.lean` |
| Capstone | `Capstone.capstone` | `TenancyCapstone.lean` |
| Pareto | `Pareto.pareto` | `TenancyPareto.lean` |
| Interleaved composition | `Machine.machine_theorem`, `Compose.sum_ni` | `TenancyMachine.lean`, `TenancyCompose.lean` |
| Price additivity of the product | `Joint.dprod_ni`, `Joint.dprod_provides` | `TenancyJoint.lean` |
| Synchronous whole machine: NI + CostComplete | `JointMachine.joint_theorem`, `joint_ni`, `joint_provides` | `TenancyJointMachine.lean` |
| Plus the coupled shared-state machine | `JointShared.jms_theorem`, `dsh_ni`, `dsh_provides` | `TenancyJointShared.lean` |
| x86 tenant isolation via PCIDs (no flush on switch), timing included | `X86.Ni.x86_ni`, `ustep_congr`, `ustep_other`, `ustep_dc`, `dc_congr`; `global_leaks` | `X86Ni.lean` |
| Whole kernel implemented on shared x86 (no flush), timing included | `X86.Link.x86_refines_kernel`, `x86_end_to_end` | `TenancyLinkX86.lean` |
| Seven components with CAS, shared CAS sequence declassified | `Declass.jmsc_theorem`, `dshc_nid`, `dprod_nid` | `TenancyDeclass.lean` |
| One-state, one-instruction machine: declassified NI (timing included) and cost-complete | `Merged.merged_theorem`, `m7_run` | `TenancyMerged.lean` |
| Restore implemented by real x86 instructions; isolation preserved; restore timing public | `Restore.rseq_spec`, `rseq_cost`, `rmixF_other`, `rmixF_own` | `X86Restore.lean` |
| Shared STLB with LRU leaks; way-partitioned STLB is NI and cost-complete | `Stlb.stlb_leaks`, `part_ni`, `part_cost_complete` | `X86Stlb.lean` |
| Unpartitionable STLB: NI under dedicated cores, or flush-on-switch with core scheduling; exact residuals | `CoreSched.pinned_NI`, `flush_ni`, `pcid_switch_leaks`, `smt_leaks` | `X86CoreSched.lean` |
| Same, for every replacement policy incl. tree pseudo-LRU | `Plru.flush_ni`, `Plru.pinned_NI`, `plru_pcid_switch_leaks`, `plru_smt_leaks` | `X86Plru.lean` |
| x86 kernel with concrete restore (`invpcid` + copy) is NI with full costs; restore price public | `RestoreHw.x86F_ni`, `x86F_ni_start`, `restore_price` | `X86RestoreHw.lean` |
| x86 kernel with per-core STLBs: refinement, NI and cost-completeness on dedicated cores; NI with flush on shared cores | `StlbLink.x86s_end_to_end`, `x86fl_ni` | `X86StlbLink.lean` |
| Cross-tenant-only STLB flush leaks even with padded price | `XFlush.xflush_leaks` | `X86XFlush.lean` |
| Shared-state coupling: counterexamples | `Shared.cas_leaks`, `Shared.pt_leaks` | `TenancyShared.lean` |
| Shared-state coupling: NI with declassified CAS, exact cost | `Shared.shared_ni`, `strict_ni`, `shared_exact`, `shared_cost_complete` | `TenancyShared.lean` |

(Namespaces are under `FormLang.Tenancy`.)

## Assumption ledger

What the proofs take as given, or do not model at all:

- **ISA faithfulness.** The hardware models are small, abstract, and written by hand:
  direct-mapped or w-way LRU caches, PCID-tagged TLBs, a BTB with 0/1
  misprediction cost, and a store-bypass scratch buffer. The results hold for these
  models. Whether real CPUs behave like them is an assumption.
- **ISA faithfulness, x86-64 subset (`X86.lean`).** The bottom ISA is now an x86-64
  subset: 4-level paging with present bits, CR3 = base | PCID with the bit-63 no-flush
  rule, a PCID-tagged TLB that page-table stores do not update, INVLPG (current PCID),
  INVPCID types 0-3, LFENCE, and WRMSR to IA32_PRED_CMD (IBPB clears the BTB) and
  IA32_SPEC_CTRL, global pages (`G`, kept across PCIDs and CR3 writes, INVPCID 2 vs 3) and
  2 MiB / 1 GiB pages (`PS`; the TLB caches the 4 KiB piece, a legal splintering),
  R/W and U/S permissions ANDed across levels and checked at CPL 3 (`ro_write_faults`,
  `user_sup_faults`; the TLB caches effective W/U), and accessed/dirty bits: walks set
  A in every entry read, a permitted walking store sets D in the leaf, and a store hit
  whose cached D is clear re-walks (`store_sets_D`, `xlate_AD`). Software page-table
  writes are still counted only by `ptWrite`; hardware A/D updates are separated
  (`noptw_pt` allows only A/D-set entries to change). XD (ORed over levels, gated by
  EFER.NXE), SMEP and SMAP (with RFLAGS.AC) and protection keys (leaf bits 59..62, PKRU
  AD/WD on user pages, read live so PKRU writes need no flush) are modeled as permission
  predicates (`allowed`, `fetchAllowed`; `smap_denies`, `pkey_ad_denies`, `nx_denies`,
  `smep_denies`, `hit_denied`). Instruction fetch is not a machine step (code is not in
  modeled memory), so XD and SMEP are checked only by `fetchAllowed`.
  Paging-structure caches (PDPTE/PDE/PML4E-level, PCID-tagged, holding table base and
  accumulated W/U/XD): walks start at the deepest hit (`psc_hit_one_load`) and ignore
  rewritten upper entries until invalidation (`psc_hit_ignores_upper`); INVLPG, flushing
  MOV CR3 and INVPCID drop them (`invlpg_clears_psc`, `movCr3_psc`,
  `invpcid_all_clears_psc`). Fills happen on every user-range load/store from a fresh
  root walk (one legal policy among those the SDM allows).
  Assumed, not proved, to match the SDM: word-addressed memory, the kernel direct map
  as an identity window above `KBASE`, CR4.PGE and CR0.WP always on, no WRPKRU/STAC/CLAC instructions (PKRU, AC, NXE, SMEP, SMAP are state fields), A/D atomicity argued only for one interleaving point (`ad_atomic_keeps_store`, `ad_plain_loses_store`, `walkL_atomic_leaf`; the machine is single-core so every step is atomic), no faults as exceptions
  (a failed walk is a no-op), a walk costs one load per entry read,
  and SPEC_CTRL bits are stored but their speculative effect lives in the
  `TenancySpecV2` channel models. `snapshot` is re-proved on x86 (`X86.Snapshot`) with a
  spec that requires no TLB entry (current PCID or global) for the page. `TenancyIsa` and the snapshot VM layer are ported
  (`TenancyX86.end_to_end`, `X86.Snapshot.caller_cost`); the RISC-V files remain for history.
- **CAS declassification (`Declass.jmsc_theorem`).** The order, issuers and operands of CAS on shared lines are public (`NID` keeps them in the purged trace). Coherence misses are reported as cache misses in `Link.Res` (`scostC`). The components are still a synchronous product, not one state.
- **Core scheduling (`X86CoreSched.lean`).** Residual STLB channel exists exactly when two tenants share one core's STLB with no flush between their slices, or run concurrently on SMT siblings (`WF` fails). `flush_ni` assumes the schedule of `enter` events is the tenant's own (public-schedule) event; the switch cost is constant. Standalone, not composed with `X86Ni.ustep`.
- **STLB (`X86Stlb.lean`).** True LRU there; pseudo-LRU and any other policy are covered by `X86Plru.lean` (the PLRU leak examples use 4 ways, one set). a standalone component, not yet wired into `X86Ni.ustep` (whose first-level TLB stays per-PCID direct-mapped). Cost-completeness is against a dedicated STLB with the tenant's share `w u` of ways, so the price of partitioning versus a whole-STLB machine (extra misses) is not bounded here.
- **Concrete restore (`Restore.rseq_spec`).** The address list `L` must enumerate exactly the tenant's addresses. The concrete sequence flushes the tenant's TLB/PSC slices and leaves its cache sets as they were, so `x86_refines_kernel` (exact costs equal to the spec) remains stated for the model `rmix`; for the concrete sequence we prove isolation (`rmixF_other`, `rmixF_own`, `rseq_cost`), not cost equality with the spec.
- **Concrete restore (`X86RestoreHw.lean`).** NI is proved on the hardware directly, not as equality with `kp.Kernel` (the spec restores TLB slices and charges `cSnap`; the real restore costs `swc + rcost` and refills later). Cost-completeness is therefore not transferred to `hstepF`. `Ls u` must list exactly `u`'s addresses.
- **STLB in the kernel (`X86StlbLink.lean`).** Refinement and cost-completeness need dedicated cores (`pin` injective); restore reloads the STLB core slice (model operation, like `rmix`). With shared cores the kernel flushes on every entry (not only cross-tenant switches) and NI is proved on the hardware, without cost-completeness. SMT co-scheduling is not modelled in the kernel (it leaks: `plru_smt_leaks`). `Plru`/`CoreSched` standalone results are no longer disconnected from `ustep`.
- **Merged machine (`Merged.merged_theorem`).** One record and one instruction stream, but each component still updates only its own field: no cross-component interaction (e.g. the shared-memory field and the cache-set field do not alias).
- **Kernel on x86 (`X86.Link.x86_refines_kernel`).** Needs the start state to satisfy `Ni.Inv` and well-formed traces (tenant programs use only their own context; branches read only the tenant's view). `restore` reloads the tenant's TLB/paging-structure-cache slice and colored cache sets from the snapshot (`rmix`): a model operation, since real x86 cannot load TLB entries. The world-switch price `swc` is a chosen constant.
- **Bounded TLB and paging-structure caches (`Ni.evict`).** User steps evict, per PCID, every other entry in the accessed direct-mapped set (`NT = 64` TLB sets, `NP = 16` sets per cache level), so `x86_ni` and `x86_refines_kernel` hold with bounded capacity (`evict_bound`). Capacity is partitioned by PCID. `shared_evict_leaks` shows that eviction shared across PCIDs breaks isolation. Real replacement policies (LRU, associativity, shared STLB) are not modeled.
- **x86 data cache (`X86.MSt.dc`).** One level, direct-mapped, 4096 sets of 8-word lines, user-range accesses only (kernel direct-map accesses bypass it). NI assumes page coloring: addresses mapping to the same set share an owner (`Cfg.colored`). No eviction or replacement policy beyond direct mapping, and no prefetching.
- **x86 tenant isolation (`X86Ni.x86_ni`).** Proved on the x86 step itself for user
  code (`mov`, `add`, `ld`, `st`, `lfence`) under any schedule of world switches that
  load CR3 (no flush), registers, CPL 3 and PKRU. Assumed, not proved: the tenant
  configuration `Cfg` (distinct PCIDs; each tenant's tables `Good`: table pages and data
  frames owned by it, table pages not data-mapped, no global leaves) and the initial
  `Inv`; user accesses at or above `KBASE` fault at the cost of one instruction (the
  direct map is supervisor-only; no walk is charged); tables change only in A/D bits (no
  kernel remapping during the run); TLB and paging-structure caches are unbounded, so
  capacity eviction is not modeled; no data cache yet. `global_leaks` shows the
  no-global-leaf condition is needed.
- **Stall prices are parameters.** The fence stall `fs`, IBPB cost `cI`, retpoline
  penalty `r` and SSBD stall `sd` are inputs. They are not derived from a
  microarchitecture.
- **Bus contention.** This is modeled as one cycle per other request in the same
  round, not as a queueing model. TDMA is modeled as a flag that removes
  contention, and its bandwidth cost is not quantified.
- **Not modeled:** hardware prefetchers, DRAM banks and row buffers, power and
  frequency channels, interrupts, SMT port contention, and transient-execution
  variants other than v1, v2 and v4 (for example MDS or L1TF).
- **uaccess / ownership** is modeled as hypotheses: `Link2.WF`, `Wq`, `OkOp` and
  `OwnC` (every side-door access targets an own address, and branches read only own
  state). Linking these to the Rust code's invariants is butterfly's work in the
  `Rust*` files.
- **Initial states.** Several results need an initial state that satisfies an
  invariant: `EInv`, `KInv`, and `Conc.Inv` (each L1 holds only its own tenant's lines).
- **Restore** is excluded from the colored whole-kernel link.
- **Cross-channel coupling.** `JM` couples channels synchronously with separate state.
  `TenancyShared` models shared-state coupling (page walk through the cache, transient
  fills of cache and TLB, CAS coherence) in one state, but over a smaller structure set:
  a direct-mapped cache, a one-level page walk (one PTE line per address), no BTB or
  store buffer, and no `Link2` kernel refinement. Its leakage is the declassified
  shared-CAS sequence (who, when, which line), and it needs the coloring hypotheses
  `hcol`, `hpte`, `hshc` and the transient-load mask (the `ok` guard).
- **Joint reference machine.** Whole-machine cost-completeness is relative to `JE` (the
  listed alternatives per channel; the cores channel is compared with itself). It also
  needs `hGW` (G's code is `Wq`), `fs ≥ 1`, and eviction start states with `KInv`/`EInv`
  and equal memory. Retpoline is covered by `pareto`, not by `JE`.
- **Concurrency** is lock-step rounds, serialized in list order within a round.
