# Rewrite callbacks for the Form term kernel

`FormLang/Rewrite.form` instantiates `KernelRows` on the **same** one-based
`KT` terms as `KernelSyntax`. `rewrite_kernel` takes a `KFinish rwLocal
rwSubst rwApply w n G` derivation and concludes `KAll rwLift rwResult n G`.
`rewrite_theorem` specializes this to a theorem row, giving both formation
in Prop and a typed closed witness. Neither theorem takes a `KCorrect`
hypothesis. `rw_correct` proves that contract in `RewriteKernel`.

## What is proved

* `RewriteSpec`: `rwMap` is structural. It traverses both children, raising
  the cutoff only in a Pi or lambda body. Variables through the cutoff stay
  fixed. `rwShift` adds the displacement to larger indices. `rwReplace`
  inserts a structurally lifted term at `cut+1` and drops indices above it
  by one. `rwSub` is **raw** substitution: no skipping, memo or beta rule.
  `rw_skip` derives an identity map for **any** leaf policy from `rwBound q t`
  and `q <= cut`. The metadata may overestimate. The two bounds for a
  binder are `domain <= q` and `body <= succ q`. `rw_pred_bound` derives
  the latter from the saturating predecessor comparison at `free_start`.
* `RewriteMove`, `RewriteTotal`: `rw_move_sound` gives the structural lift
  and a beta-normal output. `rw_zero` justifies the direct return in
  `insert`. `rw_move_total` constructs a lift at any generated cutoff and
  displacement for every `rwNF` input, preserving a non-lambda head when
  present. In particular lifting a normal application need not contract it.
* `RewriteRun`, `RewriteSound`: the operational graph has separate skip,
  decrement, direct return, lifting insertion, binder, plain application
  and contracting application rules. In the last rule a third recursive
  call uses the rebuilt argument and resets the cutoff. `rw_sound` extracts
  an intermediate structural result, a forward `KRed rwSub` derivation
  from it to the returned term, and `rwNF` of that term. The induction is
  on successful returns, not a claim that untyped beta reduction terminates.
  `rwResult` is this specification at cutoff zero. `rw_expand` and
  `rw_conversion` expand the instantiated calculus's reductions and
  conversions into ordinary raw beta closure. `rw_typed_application` uses
  both callbacks, for the dependent result type and for the term itself.
* `RewriteMemo`: `rwTrace` starts cold and remembers only completed
  `rwMove` or `rwRun` returns. `rwPut` installs the saved key in the table
  **at return**, invalidating whatever occupied that slot. No constraint
  on slot choice or collisions is required. The key is node, substitution
  (zero tag or a term), cutoff and lift, including stale lift on substitution.
  `rw_memo` proves a history invariant. `rw_hit_move` and `rw_hit_run`
  recover uncached derivations for exact hits, usable as children of any
  rule and hence in subsequent stores. `rw_wrong_cut` excludes even an
  otherwise matching hit at a changed cutoff after overwrite.

## Boundary

These are term-level proofs, not a simulation of Sys instructions. A
machine-to-graph proof must still establish faithful decoding of pointers,
keys, children and tags, valid bounds on resident terms, normality of reused
subtrees and directly returned arguments, generated indices, exact register
arithmetic, saved continuations, complete key comparisons, completed stores
and a cold table after relocation. The graph permits extra traversal in
place of a skip and arbitrary collisions. It does not count fuel, prove
physical table layout, certify hash-consing, or turn a native success bit
into a `KFinish` proof. No new axioms, kernel primitives or trust profiles.

## Reproduction and controls

From the repository root:

```sh
for f in FormLang/Rewrite*.form; do ./form --check "$f" || exit 1; done
```

`RewriteExamples` includes a closed typed identity application, insertion
under a lambda, a created redex in `(#1 #2)[id]`, and a lift overwritten by
a substitution at the same slot, then reused under a Pi. `rw_capture_distinct`
separates the open answer from captured identity by projecting the body
index. `rw_cut_distinct` distinguishes two answers at different cutoffs.
`rw_reject_hit` proves the stale lookup yields `VoidP`.

Observed negative controls: in separate private copies with sibling imports,
change only the indicated conclusion in `RewriteExamples.form`, leaving its
proof intact, and run `./form --check` on each copy. Each exited 1 naming
the changed declaration:

| Declaration | Mutation |
| --- | --- |
| `rw_no_capture` | Change the final `rwOpen` to captured `rwId`. |
| `rw_reject_hit` | Replace cutoff `k1` just after `rwType` with the actual stored `k0`. |
| `rw_created_beta` | Change the final `(kVar k1)` to `(kVar k2)`. |
