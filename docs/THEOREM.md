# Tenant isolation and its cost

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

The Lean results compare a tenant's observations in a shared run with its
observations after removing other tenants' operations. They concern the
stated machine, initial invariant and admissible traces. They do not certify
a running kernel, Linux compatibility, physical timing or a Rust implementation
with similarly named contracts. See the [build and audit](LEAN-REFERENCE.md#building-and-checking-proofs).

## What the two-tier kernel guarantees

In [FormLang.Tenancy](../FormLang/Tenancy.lean), `NI .included` preserves
results **and per-event cost vectors** under this removal. `.excluded` keeps
results only. `Provides` translates each operation without changing its owner
or result and charges at most the reference cost plus `π` per operation.
`CostComplete` means `Provides` at zero price.

`KParams.kernel_ni` uses private tenant partitions. The Linux tier is modeled
syscall code, not Linux itself. `linux_zero_cost` charges exactly its machine
cost plus isolation, and `linux_in_side` shows the same operation through the
side door. `union_complete` admits arbitrary programs on one's own partition.
`unaware_linux_only` preserves the syscall view for unaware tenants.
Check `cap_tenant_scoped`, `share_public_only`, `restore_owner_only` and
`fork_reseeds` for the ownership and freshness conditions.

`KParams.secure_cost_complete` requires a `Grounded` reference on the **same**
machine with timing included in NI. `universal_included` gives exact cost
plus `π`. With only result isolation, `universal_excluded` compares against
**solo** cost. `no_secure_provides` rules out matching a reference that leaks
through results, at any price. [Toy.isolation_price_minimal](../FormLang/TenancyToy.lean)
forces a miss on a repeated load for secure designs meeting that load spec,
not a universal switch price.

## Which hardware is composed?

[Link2.full_end_to_end](../FormLang/TenancyLink2.lean) relates the flushing
set machine to the kernel including restore. Here the Linux tier is loads
and stores, and public sharing is an identity map. The [colored variant](../FormLang/TenancyLink2Color.lean)
(`colored_end_to_end`) costs zero extra with `own a = col (a % n)` but
excludes restore. Both need well-formed code: accesses target own addresses
and branches inspect only the tenant's view (`Wq`, `OwnC`). Tenant code
cannot invoke the internal `cold` operation. These are premises, not a
pointer checker.

[Capstone.capstone](../FormLang/TenancyCapstone.lean) conjoins six separate
results: the colored link, eviction under a dedicated kernel PCID, masked
transient loads, a tenant-tagged branch target buffer, private store-bypass
scratch space and pinned cores with colored LLC, time-divided bus and no
shared lines. The last channel uses lock-step rounds, not a queue or a
bandwidth bound.

* `Machine.machine_theorem` interleaves operations on disjoint channels.
  [JointMachine.joint_theorem](../FormLang/TenancyJointMachine.lean) drives
  all six together and sums prices (`Joint.dprod_provides`). Zero extra cost
  is relative to `JE`: secure well-formed kernel code, flush-and-reload,
  fencing (`fs ≥ 1`), IBPB, SSBD and the same cores. It requires injective
  pinning, per-set kernel lines, `KInv` and `EInv` with equal memory, and
  `Conc.Inv` for private L1 contents.
* [Shared.shared_ni](../FormLang/TenancyShared.lean) couples one-level page
  walks, transient cache/TLB fills and coherent shared-line CAS. `pt_leaks`
  and `cas_leaks` explain why it colors both data and page tables, reserves
  uncolored sets for sharing, masks transients and **makes the CAS sequence
  public**, including issuers and operands. `shared_exact` compares with
  dedicated copies receiving every CAS. `strict_ni` needs CAS-free traces.
* `JointShared.jms_theorem` adds that CAS-free machine as a seventh channel.
  [Declass.jmsc_theorem](../FormLang/TenancyDeclass.lean) keeps joint
  operations containing CAS in the public trace and counts coherence misses
  as cache misses. [Merged.merged_theorem](../FormLang/TenancyMerged.lean)
  preserves this result and zero-price comparison in one instruction stream.
  Its record fields still evolve separately. Coupling inside the seventh
  field does not couple all seven.

## Test a proposed shortcut

[SetHw.cache_reset_per_set](../FormLang/TenancySetMin.lean) and
[tlb_reset_per_set](../FormLang/TenancySetTlb.lean) require a flush or a
touch of each shared set in the switch model. Evicting under the tenant PCID
can leak (`tlb_evict_leaks`). [kevict_ni](../FormLang/TenancySetEvict.lean)
uses reserved lines covering every set under a kernel PCID.
[Pareto.pareto](../FormLang/TenancyPareto.lean) compares that choice to `epre`: one fewer instruction, `n - 1` fewer TLB
misses and no flush. Masking beats fencing iff `fs > 1`, tagging is no worse
than IBPB or a retpoline with `r ≥ 1`, and private scratch beats SSBD iff
`sd > 0`. These are parameterized comparisons, not measured stalls or a
search across all mitigations. `Conc.contention_leaks` and `coherence_leaks`
show why coloring alone or bus scheduling with shared lines is insufficient.

## x86 models

Under `FormLang.X86`, [Ni.x86_ni](../FormLang/X86Ni.lean) compares user
registers and costs under any schedule of `mov`, `add`, `ld`, `st` and
`lfence`. It needs `Ni.Inv`, distinct PCIDs, good private tables and frames,
no global leaves, no data mapping of table pages and no remapping beyond
accessed/dirty bits. The direct-mapped data cache is colored. Bounded TLB
and paging-structure cache eviction is **per PCID** (`evict`). See
`global_leaks` and `shared_evict_leaks` before relaxing those conditions.

* [Link.x86_end_to_end](../FormLang/TenancyLinkX86.lean) gives refinement
  on well-formed traces and kernel `Provides` at fixed switch price `swc`.
  Its `rmix` restores saved translation and cache slices, a model operation.
  [RestoreHw.x86F_ni](../FormLang/X86RestoreHw.lean) instead uses `INVPCID`
  and direct-map copies (`Restore.rseq_spec`). The address list must cover
  exactly the tenant's addresses. A successful restore costs `swc + rcost`
  with later refills charged separately. NI survives, not cost equality to
  `rmix` or the original `Provides` claim.
* For a second-level TLB, `Stlb.part_cost_complete` compares only to dedicated
  **allocated ways**. [StlbLink.x86s_end_to_end](../FormLang/X86StlbLink.lean)
  works for arbitrary modeled replacement policies with dedicated cores and
  model restore. On shared cores `x86fl_ni` instead flushes on every entry
  and proves NI only. Padded cross-tenant-only flushes (`XFlush.xflush_leaks`),
  PCID changes alone and SMT sharing (`Plru.plru_smt_leaks`) can leak.

The [CPU models](INTEL-SDM-COVERAGE.md#model-boundaries) do not cover all
speculation, prefetching, DRAM, interrupts, SMT contention, power or frequency
channels. A cost vector cannot establish physical noninterference.
