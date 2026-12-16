# Native static policy for the proposed vertical LEAF

**Unapproved.** `x86-64-sysv/levenshtein-vertical/avx2-v1` is a review
proposal, not an installed profile, publication check or runtime claim.
This adds a client of `Release.form` to the relational proof in
`VerticalReview.form` without changing either interface.

```sh
./form --check FormLang/VPolicy.form
./form --check FormLang/VPolicyAccess.form
./form --check FormLang/VPolicyReject.form
./form --check FormLang/VPolicyClients.form
```

`vpLeaf : forall (l : RNum), VLimit47 l -> VPLeaf l vCallBytes` uses the
existing `Released`. The conclusion expands to:

```text
Released (RCycles VPCase) VFlag (VPAllowed l) VF (vpView l vpCount)
  (VPReference l vpCount) RFalse vCallBytes
```

`VLimit47` is the graph of 41 doublings from 64. `vScaleExists` with
`vNat41` supplies existence without reducing unary 2^47. The result covers
every such limit. No cost bound, pricing callback, clock assumption or
trace agreement is a premise of `vpLeaf`. The whole artifact is:

```text
c5 fd df da  c5 f5 df ca  c5 f5 df c0  c5 fe 7f 1f  c3
```

## Cases, worlds and reference

The preconditions of [FORM-VERTICAL](FORM-VERTICAL.md) and the proposed
review JSON still apply: enabled AVX2 in 64-bit user mode under Intel SDM
325383-086US and SysV AMD64 psABI 1.0, ordinary completion through near RET,
exclusive mapped 32-byte output, separate initialized 8-byte return slot,
no faults, interference, asynchronous transfer or shadow stack. This is not
a page-table, feature detection, caller or host execution proof.

`VPCases` introduces every tuple satisfying `VCaller`, `VPlaced` and
`VInput`, including physical labeling functions, RAM, projected GPRs and
YMM state. The sample witnesses nonemptiness. `VPAllowed` imposes only the
`Release` natural-number condition on clocks at legal cases and artifacts.
Every such per-case table is allowed, with no ordering across entries.
`vpClockExact` shows how the original case list reads the table.

`VPReference` generates canonical `rView` records with evidence of
`VPPackedAgreement`. This representation matters: `RViewEq` transports
arbitrary predicates and an iff is not Leibniz equality. The record retains
the machine predicates. `vpRefResults`, `vpRefReturn` and `vpRefAccess`
prove both directions against `VReference`, `VRefAdmit` and `VSeen` on all
bytes, cases and attempts, using the independent trace and physical-frame
results. Task, limit, prices and clock are shared. `vpCoverage` proves both
inclusions for this generated reference by predicate transport. It does
not assert equality with a second raw record of syntactically different
predicates, or definitional identity with Lean's `policy`.

## Total billing and competitors

* `VPolicyTable` proves digit selection preserves flags. `VPolicyFields`
  recovers `vOct` fields by quotient and parity. `VPolicyScan` folds the
  full string through pre-store and post-store states. C5 takes `xxxxx101`
  for logic, C4 additionally consumes `xxx00001` before that payload.
  DB, DF, EB and EF require register ModRM `11xxxxxx`. Only pre-store
  accepts C5 7E/FE 7F `00xxx111`. Only post-store accepts C3 followed by
  end of input. Failure drops the continuation, cancelling earlier charges.
* `vpCountNat` covers every `RArtifact`. `vpPriceExact` proves by
  `VProgram` induction that every `VAdmit b n` yields `vpCount b = n`,
  including both VEX forms on either side of the store. Thus a second
  admitted count cannot alter the bill. `vpAccept` transports any such
  parse to `VPTask`, whose converse already gives an admitted count.
* `VF` has two constructors. True bills `vBill (vpCount b)` (two
  successors), false bills `rLength b` without re-encoding. The body is
  the gate count and five saturating predecessor steps on length. Glue
  is two instructions and five bytes. `vpAccount` proves the split 3+2
  and 12+5. `vpLower` uses `vpFromNative` and the grammar/witness theorem
  `vAllLower` for every correct rival. `vpMinimum` proves both component
  minima. `vpSafety` covers all artifacts. `vpFree` chooses the same
  artifact at every case, metric and clock. `RFalse` is essential for the
  runtime switch: `vNoRuntime` gives a contrary clock example.
* Outside the grammar there is no task, result, boundary or attempt
  (`vpNoResult`, `vpNoBoundary`, `vpNoAttempt`). `vpReject` proves scanner
  failure excludes every grammar parse. `vpFailedBill` proves the failed
  instruction bill is 2. Length remains exact. A store plus RET alone is a
  success with zero gates. **Open:** the converse decoder theorem that
  every scanner success on bounded octets reconstructs a `VProgram`.
  Fallback 2 is proved for every scanner failure, not separately for every
  negated admission existential. This gap does not add or remove competitors.
  There is no parser identity proof against Lean or an external x86 decoder.

`vpRelease47` takes two pricing lemmas explicitly. `vpLeaf` supplies both.
Constant-motive eliminations keep large symbolic folds polymorphic until
arguments are available under the pinned checker. No new axioms, approval,
registration or shared build changes are required.

## Controls

`VPolicyClients` directly reduces the 17- and 18-byte streams to three
gates. It also tests missing store after a complete logic operation,
duplicated store, trailing RET and zero-gate success. `VPolicyReject`
includes empty-input exclusion.

For isolated checks copy `Vertical*.form`, `Release.form`, `ReleaseData.form`,
`ReleaseMemory.form` and `VPolicy*.form` to a private directory. Put each
pair below separately into a sibling `Control.form` and run `./form --check`
on that file. The first passed. Each other declaration failed type checking
at `control`, not at parsing or in a dependency.

```text
import VPolicy
theorem control : forall (l : RNum), VLimit47 l -> VPLeaf l vCallBytes by term vpLeaf

import VPolicy
theorem control : forall (l : RNum), VLimit47 l -> VPLeaf l vLongBytes by term vpLeaf

import VPolicy
theorem control : forall (l : RNum), VLimit47 l -> VPLeaf l vStaleBytes by term vpLeaf

import VPolicyScan
theorem control : REq RNum (vpCount vLongBytes) rFour by term rRefl RNum rFour

import VPolicyScan
theorem control : REq RNum (rLength vLongBytes) vSeventeen by term rRefl RNum vSeventeen

import VPolicyScan
theorem control : REq VPResult (vpScan vpSPre vRet) (vpPass rZero) by term rRefl VPResult (vpPass rZero)

import VPolicyRelease
theorem control : forall (l : RNum) (c : VPCounter), VLimit47 l -> VPTotal c -> VPExact c -> Released (RCycles VPCase) VFlag (VPAllowed l) VF (vpView l c) (VPReference l c) RTrue vCallBytes by term vpRelease47
```
