# Native tenant isolation and prices

`./form --check FormLang/TenancyClients.form` checks the integrated endpoint.
The eleven `FormLang/Tenancy*.form` files depend externally only on `Cost`
and its existing imports. No Lean results, kernel rules, admission profiles,
hardware traces, or trusted equality tests are imported. These are native
proofs about models, not a proof that the running OS implements the models.

## Event convention

`History O` folds an operation sequence in chronological order. `snocH`
adds an event at the end. We reason about **each** event `e` after a prefix
`t`, not just a trace's final state or total price. `TnCut T O own u t p`
is generated from empty, keeping events owned by `u` on both sides and
appending foreign events only on the full side. Thus `p` is the purged
prefix. `finite_full` and `finite_solo` recover generation evidence, and
`cut_total` constructs a cut for every `FiniteH` prefix given decidable
ownership. No induction on arbitrary inhabitants of a Church encoding is
assumed. Carriers for operations, states and tenants are at `Type2`, so
`Count`, functions over it and their Leibniz equality `TnSame` are usable.

For fixed ownership the returned events of a tenant occur in the same order
on both sides. Checking every retained event is the pointwise presentation
of the log comparison: take its preceding prefix and use that event as `e`.
There is no separate native theorem about Lean lists. `DataNI` compares
results, `TimeNI` compares charges at **every resource**, and `IncludedNI`
requires both. In particular `TimeNI` alone is not result security.
Timing excluded means timing is **not protected**, not that all costs vanish.

`ProvidesBy` exposes the translation witness instead of hiding it behind
an existential. It requires owner preservation and, at each generated
prefix and next event, equal results and `implementation ≤ reference + fee`
coordinatewise. Use `zeroCost` for zero-price provision. Charges use the
existing `Cost R`, `addCost`, `LeCost` and `EqCost`. `IsCount`/`IsCost`
are explicit where numeric algebra needs generation. Vector coordinates
are abstract natural counts, not measurements of elapsed time.

## Port map

| Native file | Proved | Preconditions, scope and still open |
|---|---|---|
| `Tenancy` | `purge_map`, `ni_transfer`, `no_secure_provides` for arbitrary translators, states and fee vectors. | Result NI transfers backwards. Timing NI does not follow from a cost inequality. Included security supplies the result premise by conjunction elimination. |
| `TenancyLocal` | `purge_sim`, `solo_final`, `restore_owner_only`, `local_view_eq`, `local_ni`. The complete owner section agrees with the solo run, including any seed or snapshots in it. | A local body reads only the owner section. Functional writes satisfy read-after-write and frame laws. This does not prove snapshot freshness or reseeding. |
| `TenancyKernel` | `kernel_solo`, `universal_excluded`, `universal_included_cost`, `secure_cost_complete`, `quota_bounds_aware`. The target is timing-included NI and provides the source with the stated fee. | Arbitrary target instructions `D` have bodies `n,y,c`. The source runs the translated bodies on **one shared state**. The kernel runs them on private copies initially equal to `s`. This is the same-machine premise at the level of denotations, not an interpreter or a claim about arbitrary unrelated machines. Owner decisions and partition write laws are explicit. Excluded NI gives actual results, not actual costs. Exact actual costs plus fee need timing NI. Quota uses generated base costs and a per-state surcharge bound, not secrecy of contention. The concrete six constructors, Linux-only trace extraction, snapshot lifecycle and HAL instruction accounting remain outside this endpoint. |
| `TenancyToy` | Register leak for any `li;st` pair satisfying the two register equations, a concrete two-event instance, impossibility at any fee, `tag_append`, `needs_miss`, `aba_time`, `isolation_price_minimal`. | `TagPath` projects away all but the tag and miss count. A hit, immediate or store is idle, flush clears, fill charges one. Even redundant fills are permitted. The arbitrary-program minimum requires a path for each A invocation, A installing the selected nonempty tag and B leaving a different tag. These are the relevant parts of the load spec. No compilation theorem from Lean `Prog` is assumed or proved. Only the **miss** coordinate is proved unavoidable. |
| `TenancyGet` | `kview`, `dataK_ni`, `secureK_ni`, `bare_warm_free`, `secureK_miss`, `dataK_timing_leak`. | Per-owner word transformers include identity get and constant put. Result is the updated word. The shared tag can be updated per operation. Included security here requires state-independent operation prices. The concrete A,B,A hit/miss control uses two reachable tags, not an empty initial tag. The separate `TagPath` model uses zero for empty. |
| `TenancyCompose` | `route_purge`, `sum_ni_event`, `sum_ni`, `prod_ni` for arbitrary observation carriers and admissible event contexts. | Each route is silent or a single owner-aligned event on the prefix (`Along`). A sum observes the specified tagged branch, a product combines both observations through arbitrary `zip`. Both queried components in a product must have the observing owner. Independent histories are folded separately. `W t e` describes an admitted occurrence, e.g. some approved whole trace extends `t;e`. No prefix-closure assumption on whole traces is needed. This is an event presentation, not a list merge/zip implementation or the reverse embedding lemmas. |
| `TenancyLink` | `slot_invariant`, `link_lrun`, `memory_ni`, `hw_refines_kernel`, `flush_cost_exact`, `flush_ni`. | Well-formed load/store issuer is fixed by address ownership. Arbitrary per-address update, old-word return and decidable address equality with write laws. Compulsory reset is modeled by eliminating dead metadata and charging two flush instructions plus a doubly cold access. The link proves return equality against the private kernel. The separate price lemma commutes the generated vectors. It does not derive this reset behavior from raw cache/TLB instructions or a processor specification. |
| `TenancyShared` | `PublicCut`, `classify_cut`, `shared_exact`, `shared_ni`, `strict_cut`. | Public actions replay in every copy, only owner observations are compared. The observer's visible slots must classify exactly its own or public actions. Each operation reads and writes one slot, which may contain arbitrary local state. Equality includes each vector coordinate at each event. Private-only prefixes recover ordinary purge. No concrete multi-slot page walk, CAS coherence or aggregate-sum implementation is certified. |
| `TenancyLru` | `burst_cut`, `evicted_rank`, `lru_no_reset_impossible` at arbitrary positive width. | Unbounded recency stack: a victim touch resets rank and clears its newer set, a distinct previously untouched foreign load increments rank, and other addresses cannot become newer unless touched. The witness is a generated victim access and `w` distinct foreign loads. The observed miss coordinate must be zero below rank `w` and one otherwise. This rules out the no-reset behavior, not all switches. Equivalence to bounded `erase/take` lists, mixed set eviction prices and a physical associativity guarantee remain open. |
| `TenancySpec` | `mit_view`, `mit_ni`, `fence_ni`, `mask_cheaper`. | One global transient sample may affect the caller's section. Confinement requires the sampled address's owner to be the caller. A barrier body ignores the sample entirely. Results and charges read the caller section. Mask versus stall comparison concerns one extra instruction versus `stall`, not hardware latency. Necessity and predictor-specific models are not established here. |
| `TenancyClients` | Nonzero saturated fee, transfer, attained one-miss bound, zero-miss rejection, two distinct foreign loads, silent projection, public replay, independent instruction/miss/flush coordinates and the equal-stall boundary. | Concrete checks of the models, not admission evidence. `Cost Prop` is used as a small resource carrier with constant basis vectors in separate coordinate tests. |

The remaining Lean tenancy family, including concrete colored/shared hardware
refinements, two-level links, ISA/x86, mixed schedulers and joint/capstone
results, is not covered simply because its abstractions fit these interfaces.

## Checks and controls

Each endpoint was individually checked with `./form --check`. The integrated
client also checks imported proofs. In addition to constructive rejections
(`register_leak`, `dataK_timing_leak`, `zero_miss_fill_rejected`), the following
independent edits to private copies of `TenancyClients.form` were **observed**
to exit 1 with `declaration NAME failed type checking`. Each started from the
unchanged client with regular sibling imports. No failing file is shipped.

| One edit | NAME |
|---|---|
| Set `tnFee` to `zeroN` instead of `tnOne` | `echo_provides` |
| Make `resetGet` always return `tnOne` instead of `succN e` | `reset_minimum` |
| Use `tnOne` again as the last event in `threeTouches` | `two_foreign` |
| Replace `silent Count` with `send Count e` in `ignoreRoute` | `ignore_aligned` |
| Expect `tnTwo` rather than `succN tnTwo` instructions for the cold access | `cold_instruction_price` |
| Drop the flush coordinate from the first operand in `flushLoad` | `secureK_price` |
| Change the replay prefix of `retain_foreign` from `twoTouches` to `firstTouch` | `retain_foreign` |
