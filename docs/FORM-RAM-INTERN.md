# What the term RAM proofs establish

These are native Form modules about `bootstrap/term.form`, not a proof that a host binary implements them. Import `RamIntern` for decoding, `RamInternPool` for search and allocation, and `RamInternRoot` for relocation. `RamInternExamples` is a client, not an import of those endpoints. There are no additional axioms, primitives or callback oracles.

## Representation and comparisons

`RIHeap` is a `Count -> Count` read function indexed by absolute **word** address. At `p` the tag is `M p`, and `riA`, `riB`, `riNext`, `riHead`, `riFree` read offsets 1 through 5. Only the first three fields and the free index participate in `RIRep M p t`. It is a least derivation, not a heap-supplied function from pointers to terms. It does not certify that `p` lies inside an allocated region. A cycle without a finite derivation is insufficient. The constructors require:

| tag | payload | stored free index |
| --- | --- | --- |
| 0 | level, 0 | 0 |
| 1 | variable index, 0 | index |
| 2, 3 | represented domain and body pointers | max(left, pred(right)) |
| 4 | represented function and argument pointers, function tag not 3 | max(left, right) |

`RIMax` encodes the actual comparison and assignment, including ties. `predN` is saturating. The scalar payload and the right free count in a composite have explicit `IsCount` witnesses. Admissible variable indices, level limits, scoping and typing are not inferred from this representation.

- `ri_invert` derives the constructor view from the actual tag. `ri_unique` inducts over one representation and inverts the other. `ri_equal M p q t u` uses those results on two represented operands and a successful word comparison `EqN p q` to obtain `KEq t u` in `KernelSyntax` terms. It does **not** assume term equality or prove the converse. Different pointers may decode alike.
- `ri_normal`, `ri_no_lam`, `ri_bound` derive `rwNF`, the non-lambda guard and `rwBound (riFree M p) t`. `ri_skip_move` and `ri_skip_run` turn the actual `+5 <= cut` test into the corresponding identity rewrite. The equations for `+5` are exact on the represented DAG. The semantic result is a sufficient bound, not a theorem of minimality over arbitrary Church encodings.
- `RamInternKey` separates a request (`RIKey`, using represented children) from the three successful field comparisons (`RIFields`) and the index calculation (`RICalc`). `ri_decode` derives the representation from these inputs. Application with a lambda on the left is deliberately excluded: that branch transfers to rewrite rather than installing a redex.

## Lookup and allocation

`RamInternSearch` takes bucket base 9900, split 2750000, offset 14010000, and variable table base 75000 as parameters to avoid expanding huge unary numerals. Tags 0 and 1 use `base + tag`. For a composite `c = max(b,a)`, ties select `a`. Below the split the address is `c + delta + tag`, otherwise `c + 4`. `RIStart` permits a nonzero cached variable pointer only for tag 1 with `a < slots`. Even there it only starts a search.

`RIWalk` is a successful search: non-null at every step, a disproved full triple followed via `+3` at each mismatch, and three actual equalities at the hit. Its cost is the number of `next` debits, excluding entry into `intern`. `ri_hit` works for any start in an `RIChain` (closed links and correct `+5` calculations). No collision freedom or canonicality is needed. `ri_lookup` in `RamInternPool` derives this from an `RIPool` and membership of the relevant bucket and cache heads (`RIHeads`). Pool membership gives some decoded term, never a claim that it is the request. `ri_empty_pool` and `ri_pool_add` cover empty and linked extension. The latter uses an old head in the pool or zero, the new representation, a protected old link frame, unchanged old data fields, and the new link readback.

`RamInternAlloc` defines `riFront base n` by six increments per record (base 2600000). `ri_front_step` establishes the stride. For a successful fresh allocation at `p`, `RIAllocate` lists seven ordered single-word `RIStore` steps: tag, a, b, old head read into +3, zero at +4, new head at bucket, then q at +5. The intervening side-table initialization must preserve the head and the heap interval through this record (`RIInit`). From the single-store read laws, `p >= base`, `IsCount p` and separation of the bucket from these six addresses, `ri_record` derives all six final values, the bucket readback, and preservation of older words other than the bucket.

`RamInternExtend.ri_allocate` additionally takes a child-closed set of older nodes, protected data addresses (offsets 0,1,2,5 below `p`, in the heap and distinct from the bucket), a request and its child membership, and the branch calculation of q using the old heap. It yields both the new representation and a copy on the old nodes. `ri_transport` with `riId` therefore preserves their terms even when an older `+4` changed. No representation of the result is a premise.

## Relocation

`RamInternMove.ri_transport` transports represented terms along a fieldwise copy on a child-closed set. `RamInternRoot.ri_root` derives closure on the chosen root's paths and the tag reads from `TermHeap` marking and moved rows. Inputs are a root below the end seeded in the marks, `HeapKeep` and `HeapWrite`, strictly older children, natural addresses and tags on those paths, realization of the generated `HeapMoved` rows and preservation of `+5` on marked records. The result is `RIRep N (F r) t` for the original `t`. Here marks may stutter between record addresses and `F` is an absolute forwarding address, not a bare live rank. The statement does not equate a logical slot with a word address or infer physical roots from the logical-slot collector interface.

## Native evidence and limits

Run each endpoint with `./form --check FormLang/RamInternNAME.form` where `NAME` is empty, `Key`, `Search`, `Move`, `Root`, `Alloc`, `Extend`, `Pool` or `Examples`. Each passed during development. The following are concrete clients, not generalizations from timing or tests:

- `riWords` has a scaled head at 0 and records at 7 and 1. `ri_collision` skips `(0,1,0)` to reach `(0,0,0)` at 1 in exactly one mismatch. `ri_after_collision` derives the requested sort. `ri_wrong_a`, `ri_wrong_b`, `ri_wrong_tag`, `ri_forged_pointer` are refutations. `ri_split_demo` and `ri_fallback_demo` exercise the strict boundary for child 7 at split 8 and 7.
- `riBindWords` holds a variable 3 and a lambda with that body. `ri_demo_skip` uses cut 2. `ri_forged_free` excludes **any** representation of the variable with `+5` changed from 3 to 0. `ri_first_allocation` is a conditional client over arbitrary memories related by the stores, not an observed machine run.
- On host `c52e3c6a`, five separate scratch clients importing `RamInternExamples` each exited 1 at `declaration bad_NAME failed type checking`: `pointer` used `nat_refl k7` for `EqN k7 k1`, `field` used a zero reflexivity proof for a requested b of 1 at pointer 1, `collision` claimed an immediate sort-0 hit at 7, `free` used `nat_refl k3` for the damaged variable's stored zero, and `skip` tried cut 1 with `nat_le_refl k1` for the lambda's bound 2.

Open boundaries: these contracts require a faithful trace of successful comparisons and stores with natural, in-range word arithmetic. They do not derive the Sys instruction trace, global layout and non-alias conditions, fuel availability, the allocation watermark check, exhaustion of the search before a miss, or correctness of cache initialization and reindexing from arbitrary RAM. Head membership, frame conditions, mark/copy effects and their linkage to actual machine slots remain execution obligations. There is no claim of completeness, type correctness from fields alone, callback correctness from an address, or unconditional native checker trust.
