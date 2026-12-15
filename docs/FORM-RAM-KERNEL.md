# RAM actions to closed Form typing

This is the numeric success-path refinement of [Kernel](FORM-KERNEL.md).
It starts with a cold memo, zero declarations, no binders and no operands.
Neither the input nor the physical step relation carries a typing judgment,
a `KStep` witness or a decoded operand list. The proof constructs them.
It does **not** start with an x86 trace or infer a trace from a success bit.

Check the proof boundaries and clients separately:

```sh
./form --check FormLang/RamKernel.form
./form --check FormLang/RamKernelAdapter.form
./form --check FormLang/RamKernelLinked.form
./form --check FormLang/RamKernelCarry.form
./form --check FormLang/RamKernelReject.form
```

## Theorems

* `rk_sim` maps any completed `RKDispatch` to `RKSim`. Given a represented
  pre-state, the latter produces a **new** represented state, preservation
  of memo correctness and one `KStep rwLocal rwSubst rwApply`. It needs
  neither a valid prior run nor a typing invariant to simulate a step.
* `rk_prefix` constructs the representation and `KernelRun` for every
  successful `RKRun`, including prefixes of runs which later fail.
  `ram_kernel_wire` independently recovers an `RKStream` of pairs from the
  header's successor through the exact end of the frame. This theorem
  needs no computational callback correctness.
* `rk_finish` inverts the physical empty-root tests and proves `RKDone`.
  This packages an actual ledger G with `KernelAccept w n G` (the concrete
  `KFinish`), RAM rows, `KAll` and `KWitnessed`. `ram_kernel` specializes
  to `RKLayout` and also supplies `RKTyped` through the **returned count**.
  For every generated index i from 1 through that word, it produces terms
  t and A decoded at the two actual pointers, a declaration kind and
  level u, and derivations `KernelType kEmpty A (kSort u)` and
  `KernelType kEmpty t A`. The theorem kind requires u=0. No lookup or
  occupied-slot premise is required. These are the transparent, expanded
  derivations of the existing calculus.
* [`ram_kernel_linked`](FORM-RAM-LINK.md) combines `ram_kernel` and
  `ram_kernel_wire` for the same `RKFinish` at `rk_ram_call`. Its only
  premises after the state parameters are `RKLayout` and that finish.
  It constructs `RKCalls rk_ram_call` from the numeric block proofs.

## Numeric state and proof

Addresses are natural **word** numbers. `RKLayout` gives the large constants
by equations so checking callers does not expand millions of successors.
The count is at 524288. The normal cap is 131072 pairs, raised to 524288
when word 524284 equals 524288. End is 524289 plus twice the count.
`RKRead` requires k=1600000, pc different from end and sp at most 524282.
It takes op and arg from I[pc] and I[pc+1] and advances pc by two.
`RKRoute` uses equality by pattern for direct hits and zero command
operands. `rk_pi_path` derives 4 from the failed 0,1,2,3,5 comparisons and
op<=5. `rk_thm_path` derives 8 from op>5, op!=6, op<=8 and op!=7.
At end the k check still applies, globals must be nonzero, ctx=50000 and
sp=100000. The observed words at 524286 and 524287 must be globals and 1.

The state order in `RKEdge` is H (stable heap fields), J (memo), M (global
words), X (context words), S (operand words), n (globals), y (ctx), f
(floor), p (sp). I is the fixed input projection. These are projections at
absolute addresses, not separate physical devices. Unobserved regions can
be padded consistently. `RKKeep` compares only below a specified frontier.
`RKPut` specifies that comparison plus the two new words, not a requirement
to zero stale memory. `RKZ` is generated from the empty root by adding
represented pairs and saving segments. `rk_keep` proves all the saved
segments survive writes above the live prefix. `rk_take` and `rk_two`
recover the actual top pairs from register arithmetic. `rk_restore` obtains
the suspended stack, old lookup, old floor and domain from a nested empty
segment. `rk_empty` and `rk_bottom_floor` distinguish the root from a nested
empty segment. Context and ledger ghost fields are not additional inputs.

| Branch | Numeric facts used to construct the decoded action |
|---|---|
| 0 | arg<=31, ready sort records at arg and arg+1, two stores at sp |
| 1 | Nonzero arg<=8192, q+3*arg=ctx, q>=50000. Induction on the zipper recovers the depth bound and binding at X[q+1]. Intern the variable and lift at cut=sub=0. |
| 2 | Nonzero i<=n. Read both words starting at 9998+2*i. |
| 3 | sp>=floor+2 and ctx<50000+3*8192. Pop to q=sp-2, inspect tag zero at S[q+1], save floor, S[q] and the level at ctx through ctx+2. New floor=sp=q. |
| 4,5 | ctx!=50000 and sp=floor+2. Read the frame at ctx-3 and the sole body. For 4 inspect tag zero and branch on level zero, then compare levels. For 5 intern the lambda and its dependent function type. Replace the body pair and restore the saved floor. |
| 6 | sp>=floor+4. At q=sp-4 check tag 2 at S[q+1] and compare its +1 word with S[q+3]. Intern tag 4 on S[q], S[q+2], then rewrite the +2 child with that argument and cut zero. The second call uses the first call's resulting memo. |
| 7,8 | ctx=50000, sp=100004, globals<16384. Check the target's type tag, also its level for 8, and equality of S[sp-4] and S[sp-1]. Publish S[sp-2] and S[sp-4] at 10000+2*n and its successor, increment n and reset sp to floor. |

`RamKernelOffsets` proves by induction that the two stride encodings are
repeated additions, in particular that the commit store fills exactly
the next one-based slot. `rk_append` preserves every earlier index.

## Interfaces and limits

* [Heap](FORM-RAM-INTERN.md): `RIRep` decodes from the stable heap
  observation H. Scalar, Pi and lambda returns require `RIReady` (exact
  numeric fields and the +5 computation). `ri_decode` constructs the term
  representation. `ri_invert` recovers constructors from tag reads and
  `ri_equal` turns equal pointers into term equality. No converse, total
  decoder, allocator success or equality oracle is assumed.
* [Rewrite](FORM-RAM-REWRITE.md): `RKCalls L` requires the three local
  graph implications in `RamKernelPort`, each returning a represented
  witness and a safe memo. `rk_ram_calls : RKCalls rk_ram_call` proves that
  interface for the finite `rrRewrite` and `rrIntern` block paths. The
  call fields after heap and memo are operation (0 rewrite, 4 intern),
  node, sub, cut, lift, new memo, result. Application uses the two input
  pointers in the node and sub positions. A substitution allows stale
  lift and requires a nonzero argument pointer. The paired rewrite
  results in `RamRewrite` supply both parts of each port directly.
* [Collection](FORM-RAM-COLLECT.md): `RKCollect` either leaves heap,
  memo and globals unchanged, or changes epoch, resets the memo and
  requires `RKCarry` only over [10000,10000+2*globals). `rk_forwarded`
  discharges it from closure, tag/free and field copy laws plus live-root
  and actual forwarding-word evidence. The forwarding map returns an
  address, not a rank. `rk_relocate` then reconstructs represented ledger
  rows. Collection is allowed at any successful commit, overapproximating
  the watermark and remaining-input tests. There is no collection case
  inside a scope. No assumption about typing or the action graph enters
  the relocation contract.

To transfer from Sys, supply an actual successful block history and its
projections, including accurate natural-word decoding, nonwrapping
arithmetic, separation and unchanged prefixes, stable touched heap fields
0/1/2/5 within each epoch, intern and rewrite paths, cold memo behavior,
root forwarding across collection and preservation through reindexing.
In particular a new epoch's stable view must agree at the relocated live
nodes. Caller return labels, k restoration, the argument-copy sequence
and intermediate stack writes are summarized by their live effects, not
proved instruction by instruction. This is a soundness implication, not
completeness, termination, a resource bound or a claim about a parser,
compiler, binary or malformed machine traces. No new axiom or primitive.

## Controls

**Proved.** `RamKernelClient` constructs the entire successful read and
finish path for `0,1 0,0 7,0` with small address bases and separate dirty
projections. Sort nodes start at 1, 7 and 13. The write of (13,1) to
words 2,3 witnesses the definition of Prop at Type. This tests the
parametric layout, not a physical alias of the production regions.
`RamKernelReject` rules out publication one word early, a four-word pop
crossing floor 2 at sp 4, a short commit, reading a nonzero domain as a
zero floor in the fixture, and theorem mode on its nonzero level.

**Observed.** All 22 modules passed individual `./form --check` runs.
Independent scratch mutations of the model with the proof unchanged
exited 1 at the following declarations:

| Mutation | Rejected proof |
|---|---|
| Read the global term one word late | `rk_do_global` |
| Save sp instead of floor | `rk_do_open` |
| Require only two words for application | `rk_do_app` |
| Require two instead of four words for commit | `rk_do_commit` |
| Read arg at pc instead of pc+1 | `rk_read` |

A private sparse 64-bit register/RAM interpreter read the unmodified
`bootstrap/term.form` (SHA-256
`f286ee40de897ba5eb3a2bc618b0d439fda529f8bf99ffbf298f80f59af07dc0`).
It compared the read-point register and live-word effects against
independent branch checks. In both header modes the three-pair client
returned (1,1) with four read snapshots and the 23-pair all-action client
in FORM-KERNEL.md returned (2,1) with 24. Twelve frames rejected: empty,
sort 32, local 1 or global 1 at start, bare open, root Pi, lambda with
arg 1, opcode 9, theorem in place of the definition, trailing operand,
application crossing a floor, and an unclosed binder after commit.
Changing 9998 to 9999, restoring floor from ctx+1, saving sp, publishing
at 10001, or fetching arg from pc caused prefix mismatches. Popping two
words at apply or checking 100002 at commit instead returned (1,0).
These finite source checks do not prove the Sys-to-block projection.
