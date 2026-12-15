# form-lang

Form is a proof language with a self-hosted development compiler and a Lean 4
reference formalization. Run these commands from a trusted checkout on Linux
x86-64. They need no scripts, language runtime, Lean, QEMU or tools on `PATH`.

```sh
./form examples/double.form double.elf            # RV64 development image
./form examples/simd.form simd.elf                # four-lane RV64V development image
./form --kind form examples/double.form double.bin # Form ISA words
./form --check FormLang/ReflectedCopy.form         # proof about this program's words
./form FormLang/ReflectedSys.form add.elf         # explicit ADD with one retirement
./form --check FormLang/SysRetire.form            # accepted Sys to scalar observations
./form --check FormLang/BootBuild.form            # self-built Stage1 compiles Sys text
./form --check FormLang/ElfExec.form              # scalar execution after ELF reload
./form --check FormLang/RamKernelLinked.form      # typed rows from checker traces
./form --audit                                   # all top-level Form roots
./form --bootstrap out                           # out must not exist
./form --cold-input inputs.bin                    # source-only RAM archive
./form --bare-request examples/mixed.form job.bin # application and required imports
./form --snapshot kit.sha256                      # review this file before packaging
./form --package kit.sha256 form-linux-x86_64.tar.gz
```

See [what Form hosts itself](docs/FORM-SELFHOST.md) for the proofs, the
byte comparisons and what still requires trust. The [host guide](docs/FORM-HOST.md)
lists seed provenance, file guarantees and resource limits.

No previous Form executable is required for a [cold build](docs/FORM-COLD.md).
The [bare RV64 monitor](docs/FORM-BARE.md) reconstructs both compilers
in memory and can check imported proofs and compile applications without a
guest operating system. Load the compiler texts and one application request
separately. Preparing a request does not check its proofs. Both cold starts
require trusted monitor bytes and readable Form sources, including the raw
register assembler. Matching outputs alone do not establish trust.

The last two commands build a [development kit](docs/FORM-KIT.md) from the
current files, including uncommitted top-level Form proofs. Choose fresh
paths. Form checks the supplied manifest, encodes and reads back the archive,
then rebuilds and audits the extracted copy before publishing. No external
archiver or Git is needed. For exactly the current **commit** instead, use
`scripts/package-form.sh NEW_ARCHIVE.tar.gz`. Unpack and run `./form` from
`form-linux-x86_64/`. The kit includes no scripts, Lean sources, RV64 seed
binaries or proof caches. Its certified publication example covers only
the registered toy model, not the compiler or an application.

See the [project completion checklist](docs/COMPLETION.md) for remaining work,
[architecture coverage](docs/ARCHITECTURE-COVERAGE.md) for the paired kernel's
proof bindings, and [acceptance record](docs/PRIORITY-ACCEPTANCE.md) for tested
snapshots and assumptions.

Release builds now require a whole-artifact correctness, composition and Pareto certificate valid in every hardware world and input case allowed by the registered contract (plus minimum modeled cycles for runtime claims); see `docs/RUNTIME-RELEASE.md`. The bootstrap compiler still emits development images without claiming runtime optimality.

Lean reference results (no `sorry`, no custom axioms; see `Audit.lean`).
This is **not** an inventory of statements already ported to Form:

| File | Result |
|---|---|
| `Cost.lean` | Resource vectors: pointwise sum and order over any resource type |
| `Core.lean` | Core calculus with exact state-threaded cost `step : Op → St → St × Cost R`; `cost_seq`: costs compose exactly |
| `Refine.lean` | Layers (`Impl`) with exact cost refinement; `compile_sim`: compiled programs cost exactly what the upper model says; `Impl.comp`: layers stack |
| `Optimal.lean` | `Optimal`, cost-complete (ε = 0) interfaces; `optimal_transfer`, `Complete.comp`, `optimal_on_machine`; `exec_mono`, `bound_preserved`: improvements below never break bounds above |
| `Stack.lean` | `Tower`: stacks of any depth; `Tower.optimal_on_machine`, `Tower.cost_on_machine` |
| `Gap.lean` | `LowerBound`, `WithinGap`; `optimal_of_gap_zero`; lower bounds and gaps transfer down through layers |
| `Tactics.lean` | `complete_of_ops` (per-operation ε = 0 check); `potential_bound` (generic lower-bound technique) |
| `Ledger.lean` | Assumption ledger, ledgered `Claim`s, foreign `Contract`s whose exactness is an assumption |
| `BoundLedger.lean` | [Assumption audits](docs/ASSUMPTION-AUDITS.md) for claims and performance bounds. Unreviewed rules stay visible. Deletion and necessity require proof. |
| `Example.lean` | Bulk copy: exact cost, lower bound over all programs, optimal at its layer and on the machine, zero assumptions |
| `Footprint.lean` | Peak and retained memory; `peak_covers`, `peak_seq_le` (budgets compose), `no_leak` |
| `Calibrate.lean` | Counts to time/energy via measured unit costs; linear, monotone, `time_compile` |
| `Online.lean` | Competitive ratios; optimal ⇒ 1-competitive; ratios transfer down layers |
| `Interference.lean` | Interference as an explicit stream; worst case over all streams; `isolated_cost` |
| `Properties.lean` | Termination, determinism, no failure outcome in the core |
| `Pareto.lean` | Instance optimality, Pareto optimality (transfers down layers), optimality within a design class, optimality conditional on a ledgered conjecture |
| `Tail.lean` | Proven worst case per path, tail bounds over weighted distributions (a p99 is a theorem), sensitivity (no cliffs) |
| [`Statistics/`](docs/STATISTICS.md) | Finite probability, inference, experiment choice, and workload assumptions behind kernel instruction percentiles |
| `Failure.lean` | Failures as specified outcomes; `exec_allowed`: no unspecified failure in any program; out-of-memory as an outcome, budgets never exceeded |
| `Security.lean` | `post_indep_cost`: safety never depends on the cost model; `ct_exec`: constant time; tenant work bounds; owned vs shared memory never double counted |
| `OnlineOpt.lean` | Best-possible online via adversary bounds; optimal under a recorded workload model (ledgered); ski rental: break-even is 2-competitive and no deterministic policy beats it |
| `Concurrency.lean` | Deadlock freedom, ranked progress: every schedule finishes within a bound (no livelock, starvation, unbounded waits); per-request progress for servers that run forever; two-thread lock example |
| `Diff.lean` | Cost over recorded traces, exact build cost diffs, improvements give non-positive diffs, closed-form scaling |
| `Erasure.lean` | Ghost state erased with exactly unchanged behaviour and cost; proven invariants remove runtime checks |
| `Separation.lean` | Heaps, footprints, locality; frame rule including exact cost |
| `Chain.lean` | Properties such as tenant isolation survive every refinement step down to the machine; one ledgered machine theorem |
| `Surface.lean` | `Fn I .full` requires exact cost equal to a valid lower bound on every resource; `Fn I .pareto` requires a proof that no correct competitor dominates it. `FnEvidence` alone is not a certified function. |
| `Levenshtein.lean` | [Distance and AVX2 contracts](docs/LEVENSHTEIN-RELEASE.md): rolling-row distance, nine-word materialization, a 12-byte inline update and a [callable 17-byte SysV leaf](docs/LEVENSHTEIN-RELEASE.md#callable-avx2-leaf) with a native example. Static bounds only, not whole-program timing. |
| `Lemmas.lean` | Generic lower-bound lemmas: zero use of a resource preserves what only that resource can change; additive resource dominance |
| `ISA.lean` | Formal RISC-V subset (li, addi, ld, sd, sfence.vma) with registers, memory, page table in memory, TLB, and per-resource costs |
| `Snapshot.lean` | The spec's `snapshot` on the ISA: meets spec, exact cost (4 insns, 1 line, 0 loads, 1 PT write, 1 flush, independent of workspace size), lower bound over all machine programs, optimal on flushes, PT writes, lines, loads; gap is 2 instructions; VM layer with exact caller costs |

| `Boundary.lean` | Boundary glue as explicit cost: `withGlue` (crossings cost exactly their declared price), `fused_exact` (fused boundaries add zero), `fused_le_called` (merging never worse); compiler passes proven no worse, `shipped_spec`/`shipped_exact`/`shipped_optimal`: shipped code costs at most (exactly, with exact passes) the stated source cost and stays optimal; call/ret example || `Tradeoff.lean` | Trade-offs across layers: a layer exposing a speed/memory knob is cost-complete and Pareto optimality transfers to the machine; hiding the knob breaks cost-completeness, the program looks optimal at its layer but provably is not on the machine, and the price of hiding is an exact gap |
| `Isa.lean` | Small ISA (registers, memory, loads, stores, branches, relative jumps) with exact per-instruction costs; linking (`Steps.shift`) and determinism (`Steps.det`) |
| `Compiler.lean` | Source language (basic ops, seq, `ifz`, `while`, `asm`) with a cost semantics that charges control flow; `compile_correct`: compiled code has the same final state and exactly the same cost vector, anywhere in any image; source determinism; separate compilation (`link`) |
| `Sys/Encode.lean` | Verified assembler and loader: `decode_assemble` (decoding the image gives back the program), `fetchW_load`, `source_to_binary`: source runs are runs of the machine fetching the binary from memory, same state, exactly the same cost |
| `Sys/Opt.lean` | Verified optimizer: `opt_sound` (same final state, cost pointwise no larger), `opt_isa` end to end, strict improvement where it fires |
| `Sys/Alloc.lean` | Bump allocator in `Sys`: exact O(1) cost, `alloc_spec`, `two_allocs_disjoint`; no GC, no hidden allocation |
| `Sys/Mmio.lean` | MMIO: `compile_straight` (instructions kept 1:1 in order, so device writes are never reordered or merged), device-visible traces, UART `putc` with a ledgered device contract |
| `Sys/Lower.lean` | `eval_writes` (changed words ≤ stores, every program incl. assembly), `copy_store_lb`, `bulkCopy_store_optimal`: `Sys` bulk copy is store-optimal over all programs |
| `SelfHost.lean` | Self-hosting obligation `CompilerSpec`; `self_hosted_correct`, `self_hosted_optimal`, `bootstrap_fixpoint`, `self_hosted_cost`: a stage-1 compiler meeting the spec inherits every guarantee |
| `Design.lean` | Progress (no stuck states); no free lunch; `language_complete`: every machine program is expressible at identical cost; `optimal_on_isa`: optimal in the language ⇒ optimal against all machine code; certified checkers (store-freedom); certified rewrites (dead-store elimination, congruence) |

| `Tenancy.lean` | Multi-tenant noninterference defined independently (purge style; timing included or excluded as a parameter); `Provides`/cost-completeness relative to a design; `ni_transfer`, `no_secure_provides`; partitioned designs are noninterfering; the two-tier kernel (Linux tier + side door): `kernel_ni`, `linux_zero_cost`, `union_complete`, `universal_included`/`secure_cost_complete` (every operation of every secure design on the same machine at exactly its cost + isolation price π); invariants `cap_tenant_scoped`, `share_public_only`, `cross_tenant_flush_unskippable`, `fork_reseeds`, `restore_owner_only`; `unaware_linux_only`; `quota_bounds_aware` |
| `TenancyToy.lean` | Two tenants on a shared machine (register + cache tag): `toy_impossible` (no design is both noninterfering and cost-complete vs the bare machine, at any price), toy kernels noninterfering, price exact, `isolation_price_minimal` (every timing-noninterfering design pays the miss the kernel pays) |
| `TenancyIsa.lean` | Kernel on the RISC-V subset: `sidedoor_snapshot_o1`, `sidedoor_flush_scoped` (deferred flush saves the caller's flush, never the world-switch flush), `mprotect_zero_cost`, `caller_cost_e2e` (through the snapshot VM tower to the machine), `deferred_invisible`, combined `end_to_end` |

| `TenancyHw.lean` | Shared memory + cache tag + TLB entry: `kernel_implements` (flush kernel = cold private partitions + π), `hw_kernel_ni`; `miss_necessary` (all NI designs); `cache_/tlb_flush_necessary`, `kernel_price_minimal` (memory-free switches); `reset_necessary` (flush or access, all switches); `evict_implements`/`evict_ni`, `isolation_price` (price = cheaper of flush and eviction) |
| `TenancyMixed.lean` | Aware + unaware threads in one address space: `naive_deferral_breaks`, `mixed_unaware_linux` (lazy shootdown), `aware_only_no_shootdown` |
| `TenancySet.lean` | n-set cache, PCID-tagged set TLB: `flush_ni`, `flush_cost_exact`, `pcid_not_enough`, `cache_/tlb_flush_necessary` (shared sets), `colored_ni`, `colored_price_zero` (page coloring: price 0) |
| `TenancyLink.lean` | `Link.kp` (KParams over the cold-partition VM): `link_lrun`, `hw_refines_kernel`, `set_end_to_end` (Linux ld/st tier only) |
| `TenancySetMin.lean` | `cache_reset_per_set` (every NI switch flushes or touches each shared set), `cache_price_lower`, eviction design `evict_set_ni` with exact cost `estep` |
| `TenancySetTlb.lean` | PCID TLB: `dom_other`, `dom_run`, `tlb_reset_per_set` (every NI switch flushes the TLB or retags each shared TLB set), `tlb_price_lower` |
| `TenancySetEvict.lean` | TLB eviction without flush: `tlb_evict_leaks` (under the tenant's PCID the switch's own TLB misses leak), `kevict_ni` (under a dedicated kernel PCID, no flush at all is NI), exact cost `kstep` (n+1 instr, 2 cache misses, 2 TLB misses, 0 flushes) |
| `TenancyLru.lean` | w-way LRU set: `flush_ni`, `lru_leaks` (associativity alone leaks), `lru_flush_necessary` (any w), `waypart_ni` (way partitioning: price 0) |
| `TenancyCores.lean` | Cores with private L1 + shared LLC: `shared_llc_leaks` (cross-core, per-core flushes can't help), `core_sharing_leaks`, `pinned_colored_ni` (core scheduling + LLC coloring: price 0), `gang_ni` |
| `TenancyCoresMin.lean` | For all ownership maps and pinnings: `coloring_necessary` (with per-core L1 flushes, NI forces different tenants into different LLC sets), `core_sched_necessary` (without flushes, NI forces different tenants onto different cores) |
| `TenancyConc.lean` | Lock-step concurrent cores, write-invalidate coherence, shared bus: `contention_leaks` (core scheduling + coloring still leak via bus contention), `coherence_leaks` (shared lines leak via invalidations, even with TDMA), `tdma_ni` (core scheduling + coloring + TDMA bus + no shared lines: NI incl. timing; price is bandwidth, not instructions) |
| `TenancySpec.lean` | Speculation (Spectre-v1 gadget in a bounds-checked side-door call, colored caches): `spec_leaks` (no barrier), `fence_ni` (timing included), `fence_price` (exactly +1 instr per call) |
| `TenancySpecMit.lean` | All transient-load mitigation designs: `mit_ni` (transient loads in own memory suffice), `mit_necessary` (any foreign transient load leaks), `fence_ni'`, `mask_ni` (index masking), `unmitigated_leaks`, `mask_cheaper` |
| `TenancySpecV2.lean` | Spectre v2/v4. BTB: `btb_leaks` (shared BTB), `ibpb_ni` (price cI+1/branch), `retp_ni` (price r/branch), `tagged_ni` (per-tenant tags, ≤1), `btb_cheapest`. Store bypass: `ssb_leaks` (stale scratch value reaches next caller's cache), `ssbd_ni` (+sd stall/call), `perbuf_ni` (per-tenant scratch buffer, no stall) |
| `TenancyCapstone.lean` | `capstone`: one statement for the chosen design (colored whole-kernel refinement + NI + cost-completeness, kernel-PCID eviction, v1 masking, tagged BTB, per-tenant scratch, pinning+coloring+TDMA). A conjunction over separate channel models, not one composed machine |
| `TenancyPareto.lean` | `pareto`: per channel the chosen mitigation is no costlier than each secure alternative (v1 mask vs fence, v2 tagged vs IBPB/retpoline, v4 per-tenant buffer vs SSBD, kernel-PCID eviction vs `epre`), with exact conditions |
| `TenancyCompose.lean` | Channel composition with disjoint state: `sum_ni` (interleaved: each op to one channel), `prod_ni` (synchronous: each op drives both, owners agree) |
| `TenancyMachine.lean` | One composed machine (nested `sum` of kernel, eviction, v1, BTB, SSB, cores channels): `machine_ni`, and `machine_theorem` = machine NI + Link2 refinement + kernel `CostComplete`; projections `kernel_of_machine`, `side_of_machine` via `sum_ni_left/right`. Channels have disjoint state; cross-channel interaction not modeled |
| `TenancyJoint.lean` | Generic synchronous design product `dprod`: `dprod_ni`, `dprod_provides` (price π₁ + π₂), `toD_sim` |
| `TenancyJointMachine.lean` | All six channels driven by one op per step: `joint_theorem` (NI + CostComplete vs `JE`), price = sum of channel prices |
| `TenancyShared.lean` | One shared state: TLB-miss page walks load PTEs through the cache, transient loads fill cache and TLB, shared-line CAS with L1 coherence. Counterexamples `cas_leaks`, `pt_leaks`; fix (colored data + page tables, uncolored shared sets, masked transients, CAS sequence declassified): `shared_ni`, `strict_ni`; `shared_exact`/`shared_cost_complete` (identical costs to a dedicated machine per tenant, price 0) |
| `TenancyJointShared.lean` | The coupled shared-state machine as a seventh synchronous component of `JM` (CAS-free ops; `dsh_ni`, `dsh_provides` at price 0); `jms_theorem`: NI with timing included and cost-complete vs `JE` plus a dedicated coupled machine per tenant |
| `X86.lean` | x86-64 subset replacing the RISC-V stand-in: 4-level walk, CR3/PCID (no-flush bit 63), PCID-tagged TLB, INVLPG, INVPCID 0-3, LFENCE, WRMSR PRED_CMD (IBPB) / SPEC_CTRL; drop-in lower-bound facts; `snapshot` re-proved (`Snapshot.cost_exact`, `lowerBound`, `optimal_resources`) |
| `TenancyX86.lean` | `TenancyIsa` ported to x86: two-tier kernel on `X86.Machine`, `end_to_end` (NI, Provides at π, unaware tenants see Linux, snapshot O(1), deferred INVLPG scoped), `caller_cost_e2e` |
| `X86Ni.lean` | Tenant isolation on the x86 model itself: per-tenant page tables and PCIDs, world switches without TLB or paging-structure-cache flush, a physically indexed direct-mapped data cache made safe by page coloring (`Cfg.colored`); `x86_ni`: each tenant's per-instruction x86 costs and registers equal its solo run under any schedule; `global_leaks`: a global leaf breaks it; bounded per-PCID TLB/paging-structure caches with eviction (`evict`), `shared_evict_leaks`: unpartitioned eviction leaks |
| `TenancyLinkX86.lean` | The whole two-tier kernel (Linux tier, side-door programs, snapshot/fork/restore, share) on one shared x86 machine without flushes; `x86_refines_kernel`: every tenant's results and full x86 costs equal its kernel view; `x86_end_to_end`: plus NI and cost-completeness at price `swc` |
| `X86Restore.lean` | `restore` as a concrete x86 instruction sequence (`invpcid` of the tenant's PCID, then direct-map stores): `rseq_spec` (implements `rmixF`), `rseq_cost` (timing independent of secrets), `rmixF_inv`/`_other`/`_own`, `rmixF_rmix` (agrees with the model `rmix` except the tenant's own TLB/PSC/cache slices) |
| `X86Stlb.lean` | Shared second-level TLB, set associative with LRU: `stlb_leaks` (shared ways leak, timing included); way partitioning `DPart`: `part_ni` (NI, timing included), `part_cost_complete` (price 0 vs a dedicated `w u`-way STLB per tenant); `lru_hit_again`, `lru_len` |
| `X86CoreSched.lean` | Per-core shared LRU STLB under core scheduling: `pinned_ni` (dedicated cores, NI for all traces), `flush_ni` (flush on every switch + no SMT sharing, NI for well-formed traces), `pcid_switch_leaks` (PCID switch alone leaks across slices), `smt_leaks` (SMT siblings leak even with flush) |
| `X86Plru.lean` | The core-scheduling results for **any** replacement policy (`Pol`): `pinned_NI`, `flush_ni`; 4-way tree pseudo-LRU `plru4` (`plru_hit_again`) with its residuals `plru_pcid_switch_leaks`, `plru_smt_leaks` |
| `X86RestoreHw.lean` | The whole hardware kernel with the **real** restore program `rseq` (`hstepF`): exact public price `restore_price` (`swc + rcost`), refills charged to later instructions; NI timing included proved directly on the hardware (`hobsF_ni`, `x86F_ni`, `x86F_ni_start`) |
| `X86StlbLink.lean` | Per-core STLB (any policy `Pol`) wired into the x86 machine (`VM2`, `tacc` on every `ld`/`st`): dedicated cores refine the kernel with STLB costs (`x86s_refines_kernel`, `x86s_end_to_end`: NI + cost-complete at `swc`); shared cores with flush on entry are NI on the hardware (`x86fl_ni`) |
| `X86XFlush.lean` | Flushing only on cross-tenant switches (price padded) still leaks via `u`'s next STLB hit/miss (`xflush_leaks`): shared cores need the unconditional flush |
| `TenancyDeclass.lean` | Declassified NI (`NID`: own plus public operations); `dprod_nid`; the coupled shared machine with CAS (`dshc_nid`, `dshc_provides`); `jmsc_theorem`: seven components with CAS, declassified NI with timing included and cost-complete at price 0 |
| `TenancyMerged.lean` | The seven components with CAS as one design: one record state (`St7`), one instruction (`Ins7`), one step (`M7`); `m7_run` (equal log to the nested product), generic transfers `nid_of_run`/`provides_of_run`; `merged_theorem` |
| `TenancyLink2.lean` | Whole kernel on shared set hardware: Linux tier, side-door programs (seq/branch on own state/loops), share, snap/fork/restore: `sim_prog`, `frame`, `hw_refines_kernel2`, `full_end_to_end` (NI + Provides at π) |
| `TenancyLink2Color.lean` | Colored hardware, no switch code: `colored_refines_kernel`, `colored_end_to_end` (NI + CostComplete, price 0); restore excluded |
| `Backward.lean` | Backward simulation: every completed machine run is a source run with the same state and cost (`compile_complete`); source and machine semantics coincide exactly (`compile_iff`); divergence is preserved |

Not in scope of a Lean formalization (tooling or hardware work): the Rust-like surface syntax and compiler, a full x86/RISC-V ISA model (the small ISA here is the stand-in; its faithfulness is a ledger entry), independent certificate re-checkers, and hardware calibration in CI.

For the Lean reference library: `lake build` and `lake env lean Audit.lean`.

Check edited proofs with `scripts/check-proof.py FormLang/Sys/Tso.lean` after building imports. The checker times Lean theorem commands synchronously to avoid counting waits for earlier proofs. It warns at 500 ms, highlights proofs above 2 s, and shows 100–499 ms timings with `--profile`. These are advisory wall times, not evidence of exhaustive search. Plain `lake build` stays parallel and does not emit these hints.

## Programs and proofs in `.form`

Run `./form examples/double.form double.elf` to check two
theorems and compile the program without Lean. For example:

```text
P 2 0 1
theorem commuted : out2 = in1 + in0 by affine
```

`P` writes a sum, `L` loads a constant, and `S` sequences two statements.
After the Sys program, put each declaration on its own line. Indent
continuation lines. `#` starts a comment.

For a named program, list the registers in order, starting at register 0:

```text
registers x y result
result = x + y
theorem commuted : out2 = in1 + in0 by affine
```

In this notation `+` wraps, `-` saturates at zero, and expressions associate
left. `[address]` loads a word or stores it on the left of `=`. Labels take
the form `loop:`. Use `goto loop` or `if x != 0 goto loop`. Comparisons are
unsigned. Unnamed registers above the declared list are compiler scratch.
`bootstrap/term.form` is a complete example.

The scalar compiler expands what you wrote. It keeps `x = x` and emits
both literals and the add for `x = 3 + 4`. Write `x = 7` if that is the
implementation you want, then check the properties that matter, including
any observed scratch registers. See [scalar translation and its proof
boundaries](docs/FORM-COMPILER.md#scalar-translation).

### Four-lane integer SIMD

Put `vectors` directly after `registers` to use four unsigned 64-bit lanes
per vector. For example, this adds five to four consecutive words:

```text
registers p
vectors values bias
p = 16
values = [p]
bias = 5
values = values + bias
[p] = values
```

`./form` emits RISC-V V 1.0 instructions directly, with no compiler flag.
You need a V-enabled target to **run** the ELF, not to compile it. Arithmetic
wraps per lane, including subtraction. See [the loop example](examples/simd.form)
and [operators, memory checks and proof scope](docs/FORM-COMPILER.md#integer-simd).

### Dependent types and proof terms

```text
def Id : forall (A : Type), A -> A := fun (A : Type) (x : A) => x
theorem keep : forall (P : Prop), P -> P by term fun (P : Prop) (h : P) => h
```

Run `./form --check FormLang/Equality.form` for a complete
definition of equality with reflexivity, symmetry, transitivity, congruence
and a dependent function example. A `def` is a transparent, nonrecursive
definition. A `theorem` needs a proposition as its target. Both can refer to
earlier explicit declarations. `forall (x : A), B` is a dependent function
type. `A -> B` is the nondependent case. Space applies a function, left to
right. Use parentheses around arguments containing binders or applications.

The Form kernel checks the declared types and witnesses, normalizes beta
redexes with capture-avoiding substitution, and compares canonical terms.
`Prop` is impredicative. `Type`, `Type1`, ..., `Type30` are successive
universes, not silently interchangeable. There are no axioms, recursive
definitions, implicit arguments, eta conversion or proof irrelevance in
this fragment. Resource exhaustion rejects the module. Definitions and
proofs are erased, not compiled into runtime functions. A dependent proof can
use `@source` for the normalized program, `@image` for the Form ISA rows and
`@payload` for the RV64 instruction bytes from the same build.

For module reuse, put `import Equality` at the beginning of a sibling
`.form` file. Imports are checked together in dependency order. Each file is
read once, cycles are rejected and imported files must contain only explicit
definitions, term proofs and their imports. All declarations share the same
namespace. Individual sources are limited to 128 KiB. Checking and emitting
an ordinary module both allow 768 KiB of source across its import closure.

`./form --check FormLang/Core.form` checks the equality
library and state-threaded cost semantics, including the exact sequencing
law. `bootstrap/parse.form` resolves term names and binders into a postfix
stream for `bootstrap/term.form`. The Python term parser is a test oracle
only. Run `python3 scripts/test-parse-native.py` to compare the streams.

### Proving properties of emitted instructions

Try `./form --check examples/image.form`. Then change `x + y` to `y + x`.
The sum theorem still holds, but `exact_row` fails because the two register
operands are in the wrong order. `@image` denotes every instruction field,
including padding, not a digest or a user-supplied description.

Run `./form FormLang/ReflectedCopy.form copy.elf`. The [copy proof](docs/FORM-COMPILER.md#image-reflection)
binds the named program to two Form instructions and the 12-byte RV64
payload. It proves destination agreement, staged file readback and two
retirements before ECALL under explicit machine assumptions. This is not
a cycle count or a proof that a particular processor conforms. Only a root
with a nonempty program can use the three atoms. Libraries take the folds
as parameters.

For an example where equal results and equal instruction counts are **not**
enough, [the checked Sys ADD](docs/FORM-RETIRE.md) doubles a register.
It requires `ADD x6,x5,x5`, not a shift by one. The proof connects the
actual source, Form row and RV64 bytes to a matching one-retirement
execution under explicit input and machine conditions.

### Register equalities (`by affine`)

`in0` through `in26` denote arbitrary initial register values. `outN` denotes
the final value. The right side is a sum of inputs and unsigned 64-bit literals.
All declared theorems must pass before publication. Plain Sys programs have
no proof obligations. Run `python3 scripts/test-form-source.py` for controls.

`bootstrap/affine.form` checks equalities for straight-line loads and adds
modulo 2^64, not Lean naturals. These instructions preserve affine expressions
in the initial registers. Evaluation at zero determines the constant, and
each unit vector determines one coefficient after subtracting that constant.
Thus agreement at all 28 points implies agreement on every input. Other
instructions are rejected for this proof rule, not approximated.

This checks the Form instruction image from the same compiler run as the
output, not the ELF independently.

### Logical deductions (`by logic`)

```text
theorem swap : A & B -> B & A by logic intro; cases 1; split; exact 3; exact 2
```

`bootstrap/logic.form` checks proofs over abstract propositions. `&` binds
more tightly than `->`, both associate right, and parentheses override this.
Use `intro` to assume the premise of an implication. Hypotheses are numbered
from 1 in introduction order. `cases N` appends the two parts of hypothesis N
to the context. `split` proves a conjunction left first, with separate scopes.
`exact N` closes a matching goal. `apply N` uses an implication whose conclusion
matches the goal and leaves its premise to prove. `mp N M` derives and appends
the conclusion of implication N from a matching hypothesis M. Start a proof
with `use NAME;` to introduce an earlier logical theorem as a hypothesis.
Imports are ordered, with no forward references or cycles. `bootstrap/module.form` prefixes
the earlier statement as an implication premise and inserts `intro`. Both
the imported proof and its consumer must pass the checker. All goals must be closed
with no extra steps. Each proof is limited to 8192 steps and formula parsing
to 128 nested levels.

### Quantified predicates

```text
theorem map : (forall i. P[i] -> Q[i]) -> (forall i. P[i]) -> forall j. Q[j] by logic intro; intro; generalize x; at 1 x; at 2 x; apply 3; exact 4
```

`generalize x` introduces a fresh, arbitrary index for a `forall` goal.
`at N x` specializes universal hypothesis N at that in-scope index and
appends the result. A `split` shares the parent indices but not indices
introduced in a sibling proof. In particular, an empty index type is valid.
`bootstrap/logic_source.form` interns unary predicate applications and constructs substitution
tables. The Form checker verifies the quantifier rules and scope. Only one
index binder can be active in a formula. `Holds[...]` is reserved for ledgers.
`FormLang/BoundLedger.form` uses these rules with competitor programs as the
indices. Its predicates are abstract, not measurements or proofs of a
particular program's cost.

### Finite ledger induction

`Holds[X,Y]` means that every proposition in the concatenation of finite
ledgers X and Y holds. `Holds[]` is true. Start a logical proof with
`induction X; split;` to prove the empty case and then the step from an
arbitrary tail to that tail with one fresh proposition prepended. X must
occur first and only once in every ledger expression mentioning X. Use
imports in a separate theorem. `bootstrap/logic_source.form` constructs
both obligations and keeps the fresh head separate from user identifiers.
The Form checker verifies both deductions. Proof-only modules need no placeholder program.
Run `./form --check FormLang/Ledger.form` to check the module
without emitting an executable. The module proves
both directions of the append law and uses it to weaken a claim. This is
a conjunction model, not a translation of Lean's list membership proof.
Abstract propositions do not assert properties of the executable.

### Trust boundary

The [kernel proofs](docs/FORM-RAM-LINK.md) derive typing for the rows of
a successful numerical checker trace. They do not derive that trace from
an executable success bit. The checker for explicit terms receives syntax,
not inferred types or reduction answers. Trust the starting sources and
monitor or seed, parser and implementation links, runtime, hardware, and
on Linux the OS and filesystem. The Lean development is an independent
reference. Passing this library does not establish consistency of the
calculus or equivalence of the two kernels.

## Rebuilding and cross-checking the toolchain

`--rebuild` produces a candidate host without executing it. `--bootstrap`
first requires the running seed to reproduce itself, then checks the next
generation, RV64 payloads, register assembler and both Form ISA fixed points.
It derives the raw assembler and both historical RV64 images from source.
The installed host needs none of those three witnesses as inputs and rejects
stale or unreadable ones.

```bash
./form --rebuild form.next --reference form
./form --bootstrap fresh-output
./form --kind serialized bootstrap/stage1.form stage1.ser
python3 scripts/test-cold-sources.py   # reconstruct assembler text and monitor bytes
python3 scripts/test-cold-virt.py --controls  # bare builds, applications and refusals
python3 scripts/check-lean-free.py      # optional external dependency test
python3 scripts/check-linux-seed.py     # independent RV64/QEMU seed reconstruction
scripts/bootstrap.sh --check-reference  # full reference controls, including Lean
```

In Form, `boot_ready` constructs the Stage1 self-build and uses the resulting
words to compile admitted Sys text on the Form word machine. The separate
Lean theorem `Stage2.NativeBootstrap.self_hosted` proves two complete generations from
the stage-zero ELF in the RV64 model without a runtime safety hypothesis.
The OS and physical machine remain outside this result. See [proofs, checks and limits](docs/M1-FIXED-POINT.md).

## Secure cost-completeness: theorem to claim map

| Plain-language claim | Theorem(s) | Kani name (rust-kernel) |
|---|---|---|
| Linux syscalls cost exactly their HAL code, no hidden surcharge beyond the isolation price π | `KParams.linux_zero_cost`, `Isa.mprotect_zero_cost` | `linux_zero_cost` |
| Linux tier + side door is cost-complete up to π: any machine program on your own partition is one operation | `KParams.union_complete`, `KParams.linux_in_side` | |
| "Secure" is noninterference, defined without reference to any kernel; timing is a parameter (ledger entry `timingLedger` when excluded) | `NI`, `Timing`, `NI.weaken` | |
| The kernel is noninterfering, timing included | `KParams.kernel_ni`, `Toy.secureK_ni` | |
| Everything any secure design on the same machine offers a tenant, the kernel offers at exactly that cost + π | `KParams.universal_included`, `KParams.secure_cost_complete`, `KParams.universal_excluded` (timing excluded: vs solo cost) | |
| The price π is minimal among secure designs (toy: the miss) | `Toy.isolation_price_minimal`, `Toy.secureK_price`, `Toy.dataK_exact` (price 0 on results only) | |
| Impossible: no design is both cost-complete vs the bare machine and noninterfering | `no_secure_provides`, `Toy.toy_impossible`, `Toy.toy_not_complete` | |
| Capabilities scoped to own tenant | `KParams.cap_tenant_scoped` | `cap_tenant_scoped` |
| Cross-tenant sharing only of public content, O(1) | `KParams.share_public_only` | `share_public_only` |
| Kernel flushes protecting others cannot be skipped | `KParams.cross_tenant_flush_unskippable`, `Isa.sidedoor_flush_scoped` | `cross_tenant_flush_unskippable` |
| Snapshot is O(1) | `Isa.sidedoor_snapshot_o1` | `sidedoor_snapshot_o1` |
| Fork/restore reseed the CSPRNG | `KParams.fork_reseeds`, `KParams.fresh_step` | `sidedoor_snapshot_o1` (covers) |
| Restore only by owner | `KParams.restore_owner_only` | `sidedoor_snapshot_o1` (covers) |
| Unaware programs see a Linux trace under any mix of aware programs (deferred flush, fork/snapshot, CoW shares hidden) | `KParams.unaware_linux_only`, `Isa.deferred_invisible` | `unaware_linux_only` |
| Quotas bound aware programs' effect on unaware ones | `Local.quota_bounds_aware` | `quota_bounds_aware` |
| End to end on the ISA model | `Isa.end_to_end`, `Isa.caller_cost_e2e` | |

Honest limits of these results:

* `Tenancy.lean` virtualizes per tenant. `TenancyHw`/`TenancySet` discharge this on shared-hardware models (one memory, set-indexed direct-mapped cache, PCID set TLB, single core): flush kernel and colored kernel are NI with timing included at exact prices. LRU associativity (`TenancyLru`, single set) and multi-core with a shared LLC (`TenancyCores`, loads only, sequential interleaving) are modeled. Not modeled: other replacement policies, prefetchers, coherence traffic; speculation only as one bounds-check-bypass gadget per call (`TenancySpec`; `TenancySpecMit` characterizes NI over all designs that choose a transient load address per call, but not other speculative channels such as branch-target or store-bypass); `TenancyLink` links only the Linux ld/st tier to `Tenancy.KParams`; `TenancyLink2` links the whole kernel (side door, snapshots, sharing as identity map) under well-formedness (own addresses, branches on own state); `TenancyLink2Color` links the colored price-0 kernel without `restore` (warm caches cannot reproduce a snapshot's cache view).
* Universality covers designs built on the same machine model (`Grounded`); designs with other primitives are out of scope. With timing excluded, the kernel is compared with each design's solo cost, not its (possibly luckier) shared cost.
* Minimality: misses necessary for all NI designs; flushes necessary among memory-free switches when tenants share a set; with memory-touching switches, a flush or an access per resource is necessary and eviction is an NI alternative (`isolation_price`); that no access mix beats both under every weighting is not proven. Under page coloring the price is 0.
* Mixed aware/unaware threads are modeled for one page's permissions only (`TenancyMixed`). Linux semantics is the reference syscall-code semantics, not a model of Linux.
* `sidedoor_cas_map_zero_copy` and `sidedoor_batch_map_exact` are not formalized here (the CoW public map is `share`).
* Not yet connected: the framekernel Rust code (Kani contracts in rust-kernel share names only, no refinement proof links them), a real x86 model (the ISA here is a RISC-V subset stand-in), real TLB/cache timing, and hardware page-table partitioning.

## `Sys`: the Lean-native systems language (`FormLang/Sys/`)

Lean runs at compile time; only the emitted `Stmt` runs on the machine. A
`Sys` program is a code generator, so its meaning *is* `Eval` of the code it
emits and `compile_correct` carries behaviour and exact cost to the ISA with
no extra trusted translation.

| File | Result |
|---|---|
| `Sys/Exec.lean` | Fuel interpreter `exec` with `exec_sound`; straight-line code cost `scost` is state independent (`straight_eval`); exact loop rule `while_exact` (cost `n·(brC+body+brC)+brC`); cost-exact Hoare triples (`Triple.seq/ifz/whilenz/straight/conseq`) and `Triple.isa` |
| `Sys/Core.lean` | `Exp` (runtime word in a register), `Sys` builder: `imm add sub load store fence`, mutable updates, `ifZero`, `whileNz`, compile-time `unroll`, inline `asm`; `sys_correct`, `sys_straight`; `simp_cost` tactic |
| `Sys/Layout.lean` | Struct layouts with compile-time offsets (offset 0 emits nothing); `offset_size_le`: every field is in bounds |
| `Sys/Examples.lean` | `copyN` (unrolled, cost by `simp_cost`); `bulkCopy` runtime loop: for every `n`, disjoint buffers, terminates, copies exactly, costs exactly `6+7n` instr, `n` loads, `n` stores, `2n+1` branches on the ISA; `snapshot` via `Workspace` layout: COW mark, 0 data copied, exactly 4 instr / 1 load / 1 store / 1 flush |

The ISA gained a `fence` instruction and a `flush` resource for this. Roadmap,
including self-hosting: `docs/SYS.md`.

## License

FormLang is source-available under the [FormLang Community License 1.0](LICENSE).
Evaluation is free for everyone. Production use is free up to and including a
US$200 million equity valuation. Above that threshold, contact the repository
owner for a separate commercial license. See the license for parent-company
rules, valuation dates, the transition period and treatment of compiler output.
