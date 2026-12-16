# From rewrite continuations to kernel callbacks

`RamRewrite` proves partial correctness of a numeric block model of `bootstrap/term.form`. The input is a successful block path, not a source or binary execution certificate. The theorem is about every such path, including nested beta and collisions, not about totality, fuel sufficiency, pointer uniqueness or typing arbitrary input terms. The modules use `RamInternKey` and `RewriteKernel` with no new axioms or term primitives.

## Interface

`H : RIHeap` reads word addresses. `RIRep H p t` is the field-based representation in [the interning proofs](FORM-RAM-INTERN.md). `rrHas H u P` means there is a term `w` represented **at u** with `P w`. `rr_known` specializes that result to any separately decoded `w` by `ri_unique`. There is no total address-to-term function, no output liveness premise and no callback oracle.

For `M N : RRMemo` the caller supplies `rrSafe H M`. Start at `rr_cold H` for `rrCold`. `rr_rewrite` and `rr_intern` each return `rrSafe H N` alongside the path's semantic result. Carry this fact between calls for the same heap observation, not across relocation. The public specializations are:

| Return | Path and represented inputs | Conclusion |
| --- | --- | --- |
| `rr_local` | `rrRewrite H M t k0 k0 n N u`, `t : a` | `rrHas H u (rwLocal a n)` |
| `rr_subst` | `rrRewrite H M t s k0 n N u`, `t : a`, `s : x`, `NonzeroN s` | `rrHas H u (rwSubst a x)` |
| `rr_apply` | `rrIntern H M k4 f x N u`, `f : a`, `x : b` | `rrHas H u (rwApply a b)` |

Here `t : a` abbreviates `RIRep H t a`. Apply `rw_local`, `rw_subst`, `rw_apply` to the witnesses for `rwLift`, `rwResult` and `KRed rwResult` respectively. Substitution allows a stale lift register, even on entry from beta.

## Execution and proof

`RamRewriteMachine.RRBlocks` is the implication preserved by every triple of predicates closed under 19 numeric blocks. `rrRewrite` and `rrIntern` start at the corresponding PC and finish at `result` with the local suffix empty. This induction principle permits single-block client proofs in execution order. It does not reference term syntax, semantic reduction or any rewrite graph. The three PC predicates contain a memo, a stack and the live registers at that label. The stack is the live suffix above the caller's own return word. Each group below is written in increasing word-address order:

* A miss pushes `[node,sub,cut,lift,p,7]`, then `[tag,right,sub,cut,lift,5]`, and enters the left child with the original registers.
* `result` with tag 5 restores the saved registers and replaces the top six words by `[tag,left_result,6]`. The right call adds one to the cutoff for 2 and 3, not for 4. This combines the initial pop with `k = k - 2` and forgets dead words. Tag 6 consumes three words and enters `intern(tag,left_result,right_result)`.
* Tag 7 consumes six words and replaces the five live slot words at the saved `p` in the **current** table. Membership after `rrPut` is either the exact new record or an old record with a different slot address. A hit matches `(node,sub,cut,lift)` and loads the result. There is no assumption about the slot function, collision freedom or the absence of nested writes.
* A tag-4 intern with a tag-3 function transfers to `rewrite([a+2],b,0,lift)` for nonzero `b`. Ordinary bucket returns use only `RIReady H u tag a b` (matching three words and the `+5` calculation), `IsCount` for a variable index or the right free index, and the non-lambda tag test for a plain application. `ri_decode` derives representation from these and the represented children. No intern rule supplies a normalized term.

`RamRewriteInvariant` folds the actual stack into a predicate on a future result pointer. Tag 5 quantifies over right results, tag 6 over intern results, and tag 7 additionally demands the graph for the saved key. `RamRewriteBlocks` proves each block preserves this interpretation. In particular a skip uses `ri_bound` and `ri_normal`, not an assumed identity graph. Variables use `addN`, `predN`, direct substitution at cutoff zero, or a fresh lift of the argument with `sub=cut=0`. `RamRewriteSpec.rr_move_head` proves lifting a non-lambda cannot expose a lambda. Thus a lifted application cannot take the beta case, whereas substitution can. `rr_blocks` composes the rules for any caller postcondition.

## What still needs a machine simulation

* Project concrete PCs, branch outcomes and successful register arithmetic to these blocks. `Count` operations require the corresponding natural-word and no-wrap facts. The drop branch uses the refined numeric guard `a = succN j` and `cut < j`, with `IsCount j`. The positive insert branch uses `cut = succN c` and `a = succN (succN c)`. Show these from the variable `+5` test, comparison against `cut+1` and predecessor arithmetic. Tag tests partition the compound and return cases. The model permits traversal instead of skipping, misses instead of hits, and arbitrary dead register values. It does not prove the converse that every modeled path is executable.
* Realize the live stack groups in RAM, preserve the prefix and avoid aliasing. In particular the miss needs twelve words, and tag 5 rewrites offsets 1 and 2 of the second group. Show the cold table's zero key cannot hit, the slot reduction yields aligned disjoint records, and word loads and writes realize `rrPut` and hit membership. The model does not derive the `k` bound or simulate address reduction.
* Choose one stable observation `H` of offsets 0, 1, 2 and 5 for all touched records within a frame, for example at its end. Prove earlier reads agree and that the lookup/allocation postconditions still hold there. `ri_hit`, `ri_record`, `ri_allocate` and `ri_transport` concern the local memory obligations, not an end-to-end connection here. Reestablish input representations and cold memo after collection. Caller dispatch below the local stack, source parsing, compilation, host execution and rejection paths are outside the bridge.

## Native controls

Run `./form --check FormLang/RamRewrite.form`, `./form --check FormLang/RamRewriteClosed.form` and `./form --check FormLang/RamRewriteExamples.form`. The closed sort client checks the complete local path. `RamRewriteToy` and `RamRewritePaths` give a concrete five-node, six-word-stride example. `rr_toy_exists` packages the inputs and paths: substituting a lambda into `(1 1)` exposes beta, publishes a memo entry and then hits it. Lifting the lambda changes its domain but skips its bound body, overwriting the same slot. A distinct caller applies the lambda directly. `rr_pipeline` proves the kernel results for those premises. The witness and its consumer are checked separately: a scratch declaration specializing the whole pipeline to the row in one proof was rejected by the native checker. The diagnostic did not distinguish a resource limit from a typing failure. No such monolithic check is claimed.

`rr_bad_return` rules out any successful cold variable intern requesting index 2 but returning a pointer representing index 1. `rr_stale` and `rr_wrong_lift` rule out the stale key and a changed lift. These are proofs, not just failed test runs.

Observed on native `./form` SHA-256 `a626f37fe997c88a38aeeffb0d1de57549a7da412de7866d79600c03b353417c`: all nine `RamRewrite*.form` endpoints passed. In private copies, change one transition at a time in `RamRewriteMachine.form` and check `RamRewriteBlocks.form`. Each returned status 1 at the named declaration:

| Mutation | First failing proof |
| --- | --- |
| Tag-3 right cutoff `c` instead of `succN c` | `rr_ok_LeftLam` |
| App miss saves 6 in place of 5 | `rr_ok_MissApp` |
| Tag 6 swaps intern operands | `rr_ok_Right` |
| Tag 7 swaps cut and lift in `rrPut` | `rr_ok_Remember` |
| Beta reads `riA` instead of `riB` | `rr_ok_Beta` |
| Drop interns unchanged index instead of predecessor | `rr_ok_Drop` |
| Hit swaps cut and lift in membership test | `rr_ok_Hit` |
