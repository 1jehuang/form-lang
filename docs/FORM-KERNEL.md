# What the Form checkers prove

> Form is built and proved end to end in Form. Lean results and `lake` commands below are frozen legacy awaiting port ([M5](COMPLETION.md#m5-form-end-to-end-retire-lean)). Do not add Lean.

This page covers proof checkers, not the [Form Kernel operating system](RESIDENT.md#linux-applications).
For writing proofs, start with the [language guide](FORM-LANGUAGE.md).
To exercise all three checkers, run `./form --check --kind rows examples/mixed.form`
from a trusted checkout on Linux x86-64. This checks the source without
emitting an image.

The following roots instead check **proofs in Form about checker models**.
Each command includes sibling imports. No Lean or emulator is needed.

```sh
for m in Kernel RewriteExamples RamKernelLinked RamKernelReject RamLinkExamples \
         RamCollectTerm RamCollectCold RamCollectExamples RamInternExamples \
         RamInternRoot RamRewriteClosed RamRewriteExamples LogicControls \
         ModAffineClient ModAffineReject; do
  ./form --check "FormLang/$m.form" || exit 1
done
```

## Baseline term actions

[KernelActions](../FormLang/KernelActions.form) models successful baseline `(op,arg)`
pairs of [term.form](../bootstrap/term.form). The input supplies neither
inferred types nor equality certificates. `KernelRun` starts with empty
globals, context and operand stack. Below, `t : A` denotes two stack cells,
not a typing premise. Indices start at one.

| Pair | Effect on the active stack segment |
| --- | --- |
| `0,u` | For `u < 32`, push `Sort u : Sort (u+1)`. |
| `1,i` | For `i` in scope, push variable `i` with its pre-binder domain lifted by `i`. |
| `2,i` | Copy the transparent term and type from committed slot `i`. |
| `3,0` | Pop `A : Sort u`, save the rest, bind `A` and start an empty segment. Maximum depth 8192. |
| `4,0` | Close on exactly `D : Sort v`. Restore the saved segment and push `Pi A D : Sort (imax u v)`. The level is zero if `v=0`, otherwise `max(u,v)`. |
| `5,0` | Close on exactly `t : D`, restoring the segment and pushing `Lam A t : Pi A D`. |
| `6,0` | Pop `x : A` above `f : Pi A D` without crossing the saved floor. Push the normalized application with substituted result type. |
| `7,0` | At root with exactly `A : Sort u` below `t : A`, append the definition and clear the stack. Maximum 16384 rows. |
| `8,0` | Commit a theorem instead, requiring `u=0` (`Prop`). |

`kernel_concrete_prefix` preserves typing across active and saved segments
even if a later step fails. `KernelAccept` requires a positive row count and
no open binders or operands. `kernel_concrete_slots` supplies a row for
every generated index through that count. `kernel_last` extracts the last.
[Rewrite](../FormLang/Rewrite.form) proves closed derivations `A : Sort u`
and `t : A` for each row, with `rewrite_theorem` specializing to `Prop`.
A reference reuses a derivation, never an axiom for its target.

[KernelClient](../FormLang/KernelClient.form) exercises all nine baseline actions. The
first line defines `U : Type` by reducing `(fun (X : Type) => X) Prop`.
The next two build `forall (P : U), P -> P` and its identity proof.

```text
0,1  0,1  3,0  1,1  5,0  0,0  6,0  7,0
2,1  3,0  1,1  3,0  1,2  4,0  4,0
2,1  3,0  1,1  3,0  1,1  5,0  5,0  8,0
```

`kernel_commit_contrast` rules out changing the first commit to `8,0`.
`KernelReject` also refutes examples with sort 32, a forward reference,
implicit universe promotion, a floor crossing, `3,1` or internal opcode 9.

## Native term extensions

The baseline action, rewriting and RAM proofs do not cover these extensions
to [term.form](../bootstrap/term.form). A separate Lean proof covers the
symbolic level algorithm below. Wire opcodes 9 and above are rejected.
Level operations 10 through 15 are **logical** codes encoded as consecutive
`(0,arg)` pairs, not new top-level opcodes.

| Code | `arg` | Postfix effect |
| --- | --- | --- |
| 10 | 1024..1055 | Push literal `arg-1024`. |
| 11 | 1056..1059 | Push parameter `u`, `v`, `w` or `z`, respectively. |
| 12 | 1060 | Replace the top by its successor. |
| 13 | 1061 | Replace `a b` by `max(a,b)`. |
| 14 | 1062 | Replace `a b` by `imax(a,b)`. |
| 15 | 1063 | Consume exactly one remaining level and emit its Sort. |

Each run starts empty and allows 64 live levels and 256 pairs including
the terminator. Underflow, interruption and unfinished runs fail. The
frame holds up to 213 distinct interned symbolic levels across collections.
Parameters range over independent naturals shared across the frame, even
in globals. [Explicit specialization](FORM-LANGUAGE.md#symbolic-universes-in-dependent-terms)
is source expansion, not fresh parameters on a slot read.

Normalization splits assignments into 16 zero/positive cases and compares
maxima of constants and shifted variables, not samples or upper bounds.
Pi uses `imax(a,b)`: zero when `b=0`, otherwise `max(a,b)`. Thus `max`
fails for `a>0,b=0`, and `Sort{u}` is not necessarily `Prop`.
[Replay cases](../scripts/test-term-replay.py) also distinguish Form from
Lean: Form identifies `imax(u,imax(v,w))` with `imax(max(u,v),w)` where
Lean replay does not.

### Symbolic level conversion

In [KernelLevelRows](../FormLang/KernelLevelRows.lean), `Expr.words_eq_iff`
proves that equality at all 80 offsets is equivalent to equality under **all**
assignments of the four natural parameters. For row `m`, parameter `i` is
positive exactly when `floor(m/2^i) mod 2 = 1`. Write each positive value as
`1+t_i`. The five words at `5*m` represent the maximum of a base and the
arms `c_i+t_i` with `c_i != 0`. The base dominates every coefficient, so
the right base alone suffices for the `imax` zero test. Conversely, the
all-zero offsets recover the base, and raising a single offset recovers
the corresponding coefficient, including absence of an arm.

[KernelLevelPool](../FormLang/KernelLevelPool.lean) models immediates and
the ordered pool at `16760144+80*i`. Interning compares all offsets and
applies the allocation guard only on misses. A symbolic result retains
a live arm in row 15, so it cannot duplicate an immediate. `Ref.eq_iff`
and `Ref.zero_iff` justify scalar equality and the `Prop` guard for represented
levels in a duplicate-free pool of at most 213 entries. `pi_formation`
uses the computed `imax` and the existing [declarative Pi rule](../FormLang/Stage2/TermRules.lean)
given checked domain and body sorts under the same parameter assignment.

[KernelLevel](../FormLang/KernelLevel.lean) consumes one complete extended
Sort run including `(0,1063)`. `run_sound` starts from any valid pool
(including empty), checks the numeric stack against expression parsing,
preserves old references and represents both the Sort level and its successor.
`Emitted.words` bounds their coefficients by 285 and 286, not their semantic
values. `conversion_iff` compares two successful runs sharing the pool,
including the first target against the second inferred type.

`run` is a block model with the native stack, pair and pool limits. It uses
natural arithmetic, models mask generation by its period, and redoes lookup
instead of trusting the variable cache (`cached_param` proves agreement for a
valid hit). The [RAM refinement below](#symbolic-level-ram-refinement)
accounts for local fuel and the interner's memory accesses. Neither proof
derives a run from machine instructions or covers the whole checker.
[KernelLevelFrame](../FormLang/KernelLevelFrame.lean) goes from an unsegmented
list of wire pairs to committed **Sort definitions**. It accepts numeric and
symbolic Sorts, copies previous transparent globals by one-based index and
checks the target against the inferred type at commit. `commit_iff` relates
the scalar comparison to equality under all assignments. No theorem commit
can succeed in this fragment: the target itself is a Sort, whose **type**
has a positive level. `accepted` proves closed typing of every committed row.
`prefix_sound` and `retained` preserve earlier slots and references through
successful prefixes, even before a later error. This projects canonical
Sort nodes to level fields. It does not implement binders, applications,
term-node allocation, garbage collection, or instruction-level behavior.

The [native compiler gate](../scripts/check-native-compiler.sh) now requires
the [RV64 regression](../scripts/test-kernel-level.py). It compares the
actual cache, pool cursor, 2,320 interned words and all 26 global Sort fields
against the [executable model](../scripts/KernelLevelReplay.lean) on a
13-definition frame and seven failing extensions. An invalid theorem,
wrong type, zero or forward reference, interrupted level, malformed commit
and unfinished definition each fail at row 14 without overwriting that row
or changing the preceding committed values. These are observations on
prefilled RAM, not a machine refinement proof. With Lean, Python,
`bootstrap/native.elf` and RV64 QEMU, run:

```sh
lake build FormLang.KernelLevelFrame
python3 scripts/test-kernel-level.py
```

### Symbolic level RAM refinement

The [word-addressed model](../FormLang/KernelLevelRam.lean) refines one part
of this algorithm. `Ram.Rep m P` requires RV64-sized words, at most 213
tables, `[9915] = 16760144 + 80 * P.length`, and all 80 words of each
allocated table at the corresponding address. Unused RAM need not be zero.
`Ram.execute` takes **only memory and fuel**. At entry to `level_intern`,
`Ram.Block m 16760064 u` relates the temporary to the proposed table.

* [Search](../FormLang/KernelLevelRamSearch.lean) tests the cursor before
  each candidate and stops at the first unequal offset, at all 80 equal
  words or on fuel exhaustion. `lookup_spec` accounts for the comparisons
  in order. `lookup_read` bounds both addresses and identifies the actual
  table words even on a failing search. The structural limit of 213 attempts
  cannot truncate a search of a represented pool.
* [Interning](../FormLang/KernelLevelRamIntern.lean) charges 80 up front,
  then one per comparison. `required_bounds`, `lookup_stop` and `lookup_left`
  give the exact threshold and remaining fuel, with 17,120 units sufficient
  for any single search. `execute_iff` relates success **in both directions**
  to `KernelLevel.intern` with enough fuel. A hit changes no memory, even in
  a full pool. On a miss the guard is `p ≤ 16777136`. An allocation copies
  all 80 words in order before advancing `[9915]`. `Post.frame` preserves
  every other address and `execute_sound` transports the semantic reference
  for a live normalized table in a valid pool. `execute_reject` characterizes
  failure exactly: insufficient fuel or a full-pool miss, with no writes by
  this block.
* [Clients](../FormLang/KernelLevelRamOps.lean) initialize the four cache
  slots and cursor from dirty RAM. `successor_eq` and `successor_sound` cover
  `level_succ`, also used by `level_sort`. For represented inputs bounded by
  285, `lift_read` bounds each source word by 285 and each result by 286.
  Given RAM for a successful `run`'s output pool and at least 17,120 fuel,
  `replay_sort` recovers the same inferred level, changing at most the
  temporary even at capacity.
  `parameter_eq` and `parameter_sound` cover the cache bypass and successful
  cache writes. A cache hit needs no fuel. Failure of the interner does **not**
  undo earlier writes to the temporary or earlier level operations.

These are block proofs, not extraction from `term.form` or verification of
its compiled instructions. The parameter mask is materialized from
`Table.param`, not derived from its register loop. The binary row builder,
level stack, surrounding frame and total checker fuel are not refined here.

The [native compiler gate](../scripts/check-native-compiler.sh) requires both
the Sort-frame regression above and the [RAM regression](../scripts/test-kernel-level-ram.py).
The latter runs the [fixtures](../scripts/KernelLevelRamReplay.lean) on
the unchanged RV64 checker. Eight halts compare status, Sort fields, cache, cursor
and all 17,216 words from the stack through the last unused word. After 71
declarations fill the 213 tables, a last-slot hit succeeds but both a fresh
successor and a fresh parameter fail at declaration 72. Inserting a global
action or a forged level pointer into a valid run stops the checker after
two allocations instead of reaching the third and committing. The unchanged
control commits two definitions using all three allocations. Two levels
that differ **only at offset 79** are `imax(imax(u,v),w)` and
`imax(imax(imax(z,u),v),w)`. Each checks against its own successor but
exchanging them at commit fails.
These guest observations are separate from the proofs above.

```sh
lake build FormLang.KernelLevelRamOps FormLang.KernelLevelFrame
python3 scripts/test-kernel-level-ram.py
```

### Other conversion extensions

At application and commit, type conversion can go beyond identical beta
normals. Function eta contracts `fun x => f x` only if `x` is free nowhere
in `f`, including nested domains. Comparison can ignore checked proof
arguments on matching spines before or after eta (proof-domain Pi tag 6,
application tag 5), never propositions or data indices. The actual arguments
remain for substitution and scope checks. Comparison does not rewrite the
submitted witness or establish general Lean equivalence.

### Native inductive types (trusted-base change)

Church encodings cannot compute decision procedures whose result lives in
the encoded type itself (equality on Church `Nat` drops a universe level).
The term kernel therefore admits native inductive types (parameterized and
indexed extensions below). Surface syntax, all at top level with an
empty context and committed immediately:

<!-- native-example:Nat -->
```form
def Nat : Type := %type
def zero : Nat := %ctor
def succ : Nat -> Nat := %ctor
def natRec : forall (C : Nat -> Type), C zero -> (forall (n : Nat), C n -> C (succ n)) -> forall (n : Nat), C n := %rec
```

Use `%type` for each new family. Mutual blocks (`%mtype`) are not supported.

Rules enforced in `bootstrap/term.form` (wire opcodes 10 `%type`, 11
`%ctor`, 12 `%rec`, heap tags 7/8/9):

- `%type` only at `T : Sort u` with `u` not Prop. Families and constructors share one pool of 2499 four-word rows in `[16600004,16610000)`, between the heap and the tag heads. Exhaustion reports `declaration X failed: too many inductive types`.
- `%ctor` belongs to the most recent open family. Its type must be a
  non-dependent Pi chain ending in the family. Every domain is the family
  itself or free of it (strict positivity, no nesting, no negative or
  higher-order occurrence). Constructors after a recursor are rejected.
- `%rec` seals the family. The kernel synthesizes the canonical recursor
  type (motive into any `Sort u`, one minor premise per constructor with
  induction hypotheses for recursive arguments) and requires the declared
  type to be convertible with it. The user cannot choose the rule.
- Iota: `rec C m1..mk (c_i a..)` reduces to `m_i a.. (ih..)` where each
  recursive argument contributes `rec C m1..mk a`. Only on a constructor
  head with full arity. Non-lambda heads in `contract` dispatch to iota.

`by decide` elaborates to the global named `decide`. The library
(`FormLang/Native.form`) defines `decide : Holds yes` with
`Holds b := bitRec Type1 Truth Falsity b`, so `by decide` checks `Holds e`
exactly when `e` iota-reduces to `yes`. Soundness of each decision
procedure is a Form lemma (for example `beq_sound : Holds (beq a b) -> EqNat a b`),
not a kernel rule. Rejection regressions: wrong recursor type, negative and
nested-negative occurrences, `%type : Prop`, dependent constructors, late
constructors, binder-nested `%rec`, and `Holds (beq zero (succ zero))`.

Trusted additions: positivity check, recursor synthesis, iota. No new axioms.

Native declarations normalize their declared type with full delta
(`force_nf`), never the head-only `force` used for Pi and Sort shape
checks. A folded alias would otherwise hide a negative occurrence:
`def Neg : Type := W -> W; def w : Neg -> W := %ctor` was accepted by
e2ec3ea2. Regression: `test-native-inductive.py` 'negative alias', with a
mutant that restores the head-only force and must accept it.

#### Parametric families (v1, trusted-base change)

<!-- native-example:List -->
```form
def List : Type -> Type := %type
def nil : forall (A : Type), List A := %ctor
def cons : forall (A : Type), A -> List A -> List A := %ctor
def listRec : forall (A : Type) (C : List A -> Type), C (nil A) -> (forall (x : A) (xs : List A), C xs -> C (cons A x xs)) -> forall (l : List A), C l := %rec
```

- `%type` at `(A1 : Type) -> .. -> (An : Type) -> Type`, `n <= 8`,
  uniform, closed, non-dependent parameters, no indices. Row word `+2`
  holds `n` (it held an unread sealed flag; sealing is `9920` alone). Rows
  stay four words, so the pool cap is unchanged at 2499.
- `%ctor` must start with exactly `n` binders whose domain is the sort
  `Type` by node identity after full normalization, and end in exactly
  `I #(k+n) .. #(k+1)` (the parameters in order, no index instance). Each
  field domain is that family instance (recursive), a parameter variable,
  or a closed term free of `I`. Fields never refer to earlier fields. The
  constructor type then lives in `Type 1`, which no longer bounds field
  sorts, so a closed Type-sorted field must be small: a native family at
  full arity or a closed non-dependent arrow of small types or into a
  proposition. `Type`, `Nat -> Prop` and other large fields are rejected.
  Not in v1: fields that apply parameters (`A -> A`, `List A` as a non
  recursive field of another family), nesting, dependent fields.
- `%rec` must start with the same `n` parameter binders and its motive
  domain must be headed by `I`. The synthesized type binds the parameters,
  then `C : I A.. -> Sort s`, and replays field domains with parameter
  variables shifted to their recursor depth.
- Iota requires full arity: the recursor applied to `n + 1 + ctors`
  arguments and the constructor to `n + k`. The fields are the outermost
  `k` constructor arguments, and the induction hypotheses reuse the
  recursor's own spine, parameters included. The constructor's own
  parameter arguments are never read. For a well-typed redex they are
  convertible with the recursor's: the major has type `I q..` and must
  convert with `I p..`, and conversion of two spines on the same rigid
  native head compares arguments pointwise (there is no delta or eta for
  tags 7/8). So choosing either side yields convertible results and the
  choice cannot change a verdict.

Regressions in `test-native-inductive.py`: List length and Prod snd by iota
(and their wrong-value rejections), 8 parameters accepted and 9 rejected,
a dependent parameter, a param domain of `Prop`, an index-style result,
swapped parameters, a missing parameter, a field using a field, nested
and other-instance occurrences, a negative parameter field, large fields,
and wrong recursor parameter count or minor. Mutants (each must flip its
case): no field smallness, any parameter order in the result, iota that
misses recursive fields, head-only force. The field-uses-field check has
no flipping mutant because smallness already rejects a type-valued field
(defense in depth).

Trusted delta: parameter telescope check, family instance match, field
smallness, shifted recursor synthesis, arity-shifted iota. No new axioms.

#### Explicitly raised families (trusted-base change)

One non-indexed shape can also return `Type1`: `Type -> Type1`. This is
an explicit family, not a rule converting every `Type` to `Type1`. For
example [ULift.form](../FormLang/ULift.form) wraps a small value, then
uses the ordinary recursor to recover it. Lowering a wrapped value reduces
by iota. Wrapping a lowered arbitrary value is proved to give the original
by induction, **not** a new eta rule. A fixed-width carrier can therefore
serve as the value domain of a `Type1` execution contract without assuming
extensionality for a phantom function representation.

The normalized family type must have exactly one uniform small parameter
and no indices for this case. Empty, multi-constructor and recursive
families still follow the parametric rules above. The existing constructor
sort is already `Type1` for families with a parameter. Exact self-recursion
is allowed. A closed external data field still has to be small. The third
word of a tag-7 type node records the result sort level minus one, so
`small_head` rejects a raised type even after full application, under an
arrow or through an alias. This restriction concerns constructor fields,
not index domains of other families. The pool layout, recursor synthesis,
conversion, iota and axiom set are unchanged. `test-native-inductive.py`
also checks mutants that omit this level, ignore it, or bypass positivity.

### Axioms

**Trusted-base change.** The kernel has two axioms, `propext` and
`Quot.sound`, plus the four opaque quotient constants (see
[Quotients](#quotients)). All of them hold in Lean. `funext` is a
theorem derived from `Quot.sound`, as in Lean. Form has no classical
axioms: there is no excluded middle, no choice and no `Classical`. CIC
with impredicative `Prop`, propext and quotients is consistent, and
excluded middle is independent of it.

```
def propext : forall (a b : Prop), (a -> b) -> (b -> a) ->
  forall (P : Prop -> Prop), P a -> P b := %propext
```

The user supplies the declared type `T` and nothing else. The kernel
(`new_propext` and `new_quot` in `bootstrap/term.form`, wire actions 15
and 16 to 20) writes the fixed statement `S` as ordinary actions and
runs them. This is the same path as recursor synthesis. The commit then
converts `T` to `S`, so `T` can only be an alias of `S`. In `S`,
equality is Leibniz (`forall P, P x -> P y`), which is how every Form
library defines `Eq`. `propext` is curried, and Lean's `Iff` form is a
one-line corollary (`propext_iff` in `scripts/test-form-axioms.py`). An
axiom has no value (it is opaque like a theorem), must be at top level
and is committed immediately. `%funext` (formerly action 16) is retired
and is now a syntax error.

**Tracking.** Each global `g` has an axiom mask at kernel word
`1580000+g`: 1 for propext and 2 for Quot.sound (4 was funext and is
unused). Words of 8 and above are quotient kind words (below) and read
as mask 0. Each global read (`2,i`) adds the read global's mask to the
current declaration, and the commit stores it. The axiom's own bit is
included. Masks are therefore transitive through definitions, theorems
and tactic output, like Lean `#print axioms`. `form --check` prints them
after the verdict:

```
checked pe by term axioms: propext
checked two by term axioms: Quot.sound propext
```

A declaration that uses neither axiom prints exactly the old line.
The [service audit](SERVICE-PROOFS.md#development-gate) matches each
report to its commit in a freshly checked frame and rejects unlisted
dependencies. [Allowed uses](../scripts/form-axiom-allow.tsv) include
`Quot.sound` via `funext` in `Ext.form`. Run
`python3 scripts/check-form-audit.py --self-test`. It rejects malformed
reports, missing mappings, a weaker but well-typed `drive_fits` and
unapproved uses of `propext` and `Quot.sound`. Merely declaring quotient
constants adds no axiom to a theorem.

### Quotients

```
def Quot : forall (A : Type), (A -> A -> Prop) -> Type := %quot
def qmk : forall (A : Type) (r : A -> A -> Prop), A -> Quot A r := %qmk
def qlift : forall (A : Type) (r : A -> A -> Prop) (B : Type) (f : A -> B),
  (forall (a b : A), r a b -> forall (P : B -> Prop), P (f a) -> P (f b)) ->
  Quot A r -> B := %qlift
def qind : forall (A : Type) (r : A -> A -> Prop) (B : Quot A r -> Prop),
  (forall (a : A), B (qmk A r a)) -> forall (q : Quot A r), B q := %qind
def qsound : forall (A : Type) (r : A -> A -> Prop) (a b : A), r a b ->
  forall (P : Quot A r -> Prop), P (qmk A r a) -> P (qmk A r b) := %qsound
```

These are Lean's `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind` and
`Quot.sound` at the literal sort `Sort s` of `A` (s < 32) and, for lift,
`Sort v` of `B`, read from `T`. Symbolic levels are rejected. Each
instance is an instance of Lean's universe-polymorphic constant.
`FormLang/Quot.form` declares the `Type` instance.

- **Opacity.** All five have no value. Only `qsound` is an axiom (mask
  bit 2, reported `Quot.sound`). The others store a kind word: 8 Quot,
  16 mk, 24 ind, `8 * (mk + 8)` lift, which names lift's paired mk.
- **Order.** Per sort `s`, `Quot` and then `mk` are declared once each
  (registry at kernel words `1596400+s` and `1596432+s`). `lift`, `ind`
  and `sound` need that sort's `mk` and refer to it in `S`. A second
  Quot or mk of the same sort, mk before Quot, and lift before mk are
  rejected.
- **No dropped axioms.** A quotient declaration whose `T` reads an axiom
  is rejected, because its kind word would otherwise hide the mask.
- **Iota.** In intern's iota path, `qlift A r B f h (qmk A' r' a)`
  reduces to `f a` when the major's head is exactly lift's paired mk.
  It is a tail call, so the memo and continuation see the result. A
  variable major, another constant of mk's type, or the mk of another
  sort does not reduce.

`funext` (`FormLang/Ext.form`): with `FunRel A B u v := forall x,
Eq (B x) (u x) (v x)` and `funApp q x := qlift F (FunRel A B) (B x)
(fun u => u x) (fun u v h => h x) q`, the proof is `qsound F (FunRel A
B) f g h (fun q => P (funApp A B q)) pf`. It checks by quotient iota and
eta and reports only `Quot.sound`.

Known limitations: the lazy converter does not unfold a folded (delta)
major under `qlift` itself, so such goals are decided by the normal-form
fallback. `form --eval` does not reduce `qlift`.

Regression: `scripts/test-form-axioms.py` checks exact report lines for
propext, its Iff form, derived `funext` closing `add zero = id` (not
convertible, needs induction), funext at Prop/Type/Type1 domains and a
Prop codomain from Prop- and Type1-sort quotients, quotient iota through
a delta-folded mk, an axiom-free `qind` use, and a theorem using both
axioms. It rejects one-directional, swapped and Type-level propext,
`%funext`, quotients at a symbolic level, as a non-telescope or with a
wrong statement, iota on a variable major, on another mk-typed constant
and on another sort's mk, a second Quot or mk, mk before Quot, lift
before mk, lift without, with a reversed, weakened or trivial respect
hypothesis, a swapped sound, sound with a Type motive, a quotient type
that reads propext, nested or applied or proof-position axioms,
misspellings, `%em`, `%choice`, excluded middle declared as propext or
qsound, an excluded-middle attempt using both, and a `False` derivation
that collapses a two-point type through a total relation. Mutants:
removing the statement conversion accepts excluded middle as
`%propext`, removing propagation drops the `via` report, removing
quotient iota breaks `funext`, and removing sound's own bit drops its
report.

Open (Lean parity): mutual and nested native inductives and structure
eta are not implemented.

### Indexed families

`def I : forall (A1 : Type) ... (An : Type) (i1 : D1) ... (im : Dm), Type := %type`
declares a family with n <= 8 Type parameters followed by m <= 4 indices.
Each index domain is closed or a first-order term over the parameters and
earlier indices (variables, globals, constructors, applications). Sorts,
proofs, lambdas and mentions of I are rejected. A constructor's result is
`I A1..An t1..tm`: the parameters must be exactly the bound parameters, and
each ti passes the same first-order index check. Recursive fields
`I A1..An u1..um` may use any indices.

The recursor motive binds m indices then the major, and the count must equal
the declared m. Each minor's hypothesis for a recursive field and its target
use the indices from the field type and the constructor result. The major
binds the indices, then x. Iota on `rec .. t1..tm (c A.. fields)` builds the
hypothesis `rec .. u1'..um' r` where the field's index terms are instantiated
with the constructor arguments by sequential beta, outermost first. Vec, Fin,
EqT (symmetry by recursion), Le and a two-index Walk check, including
stuck-major steps. `--eval` reduces indexed recursors. Tests:
`scripts/test-native-inductive.py` (accept, reject, mutants for kept major
indices, substitution order, missing index remap, unchecked result
parameters and missing lambda rejection).


## Baseline rewriting

[KernelTyping](../FormLang/KernelTyping.form) allows closed weakening,
forward beta reduction of witnesses and symmetric conversion of types to
well-sorted types. These are rules of this calculus. `rw_correct` discharges
`KCorrect` for `rwLocal`, `rwSubst` and `rwApply`, not arbitrary callbacks.

* `rwMap` raises the cutoff only in a Pi or lambda body. Substitution
  replaces `cut+1` with a lifted argument and decrements higher indices.
  `rw_skip` justifies skipping a subtree whose free-index bound is at most
  the cutoff. `rw_move_total` constructs lifts of normal terms.
* `rw_sound` factors a successful substitution into raw capture-avoiding
  substitution, forward reduction and a normal result. Rebuilding an
  application can expose a lambda and restart substitution at cutoff zero.
  `rw_expand` and `rw_conversion` relate this to raw beta closure. This is
  not termination of arbitrary beta reduction.
* `RewriteMemo` starts cold and stores **completed** results at return,
  overwriting the current slot. A hit needs the entire key `(node,sub,cut,lift)`,
  even a stale lift during substitution. `rw_memo` permits collisions.
  `RewriteExamples` checks capture avoidance, newly created redexes and
  rejection of a stale key.

## Baseline RAM refinement

[ram_kernel_linked](../FormLang/RamKernelLinked.form) needs `RKLayout`
**and a successful block history** `RKFinish` at `rk_ram_call`. It recovers
the exact action stream, acceptance and typed terms at both actual pointers
of every row through the returned count. No callback correctness premise
remains. `rk_sim` constructs one decoded step, `rk_prefix` the run and
`rk_finish` the final ledger.

Addresses are word indices. The count at 524288 precedes the pairs, capped
at 131072, or 524288 when word 524284 equals 524288. Context, operand and
continuation stacks start at 50000, 100000 and 1600000. Slot `i` starts at
`9998+2*i`. Success publishes `(row count,1)` at 524286. `RamKernelClient`
uses scaled bases for `0,1 0,0 7,0` (define `Prop` at `Type`).
`RamKernelReject` rules out publishing one word early or a short commit.

### Interning

[RIRep](../FormLang/RamIntern.form) recursively decodes six-word records
`[tag,a,b,next,head,free]`. Sorts and variables (0,1) store a level or
index and zero, with free count zero or the index. Pi and lambda (2,3)
store child pointers and `max(left,pred(right))` on their free counts,
with saturating predecessor. Application (4) takes the maximum without
decrement and excludes a lambda head.

Only fields 0, 1, 2 and 5 matter to decoding. `ri_equal` turns equal
represented pointers into equal terms, not conversely.
`ri_normal` and `ri_bound` justify reuse and skipping. Representation alone
certifies neither allocation nor typing. `ri_lookup` needs valid pool heads
and a successful chain walk comparing all three fields, even for cached
variables. `ri_record` and `ri_allocate` require ordered stores, separation
and protection of older fields. `RamInternExamples` checks a collision and
refutes a forged free count. `ri_transport` preserves terms on a child-closed
set under fieldwise copying.

### Numeric rewrite

[RamRewriteMachine](../FormLang/RamRewriteMachine.form) models live
registers, memo and the stack suffix above the caller. Return tags 5, 6 and
7 resume the right child, intern both results and remember the saved key,
respectively. `rr_rewrite` and `rr_intern` preserve `rrSafe` for one stable
heap view. `rr_local_safe`, `rr_subst_safe` (nonzero argument pointer) and
`rr_apply_safe` give represented results to `rk_ram_calls`. `RamRewriteClosed`
checks a cold skip. In `RamRewriteExamples`, `rr_pipeline` consumes the
nested beta, memo hit and overwrite paths constructed separately by
`rr_toy_exists`. `rr_wrong_lift`, `rr_stale` and `rr_bad_return` refute
incorrect results.

### Collection

The checker can collect after a commit with empty stacks. Seed **both**
words of each global and account for every other live pointer. Children
must occupy older aligned slots. [TermHeap](../FormLang/TermHeap.form)
proves descending marking covers reachable nodes (not minimality), ascending
live ranks preserve order without moving upward, and `heap_root` preserves
evaluation. Sharing and repeated roots are allowed.

[ram_collect_term](../FormLang/RamCollectTerm.form) uses six-word bases `A`
(starting at 2600000 in the checker). The old slot `r` retains its forwarding
**address** `A(F r)` at `+3`, not its rank `F r`. Preserve links through
child and root updates and copy `+5` intact. Relocation preserves range and
decoding. `ram_collect_cold` separately invalidates nonzero memo keys without
clearing every payload.

[ram_link_sweep](../FormLang/RamLinkSweep.form) constructs the `RKCollect`
branch with a cold memo. Supply the mark, rank, field-copy and ordered root
walk evidence, `RcAligned` for children and `RLCover` for root coverage,
snapshot agreement and separation of links from stores. `RamCollectExamples`
checks a damaged link. `rl_missed_type` shows why moving only the term fails.

## Logic

[Logic](../FormLang/Logic.form) proves `l_sound`: given a scoped root,
`LAccept` implies a natural deduction derivation in the empty context.
The decoded `(op,i,j)` steps of [logic.form](../bootstrap/logic.form)
implement `intro`, `split`, `exact`, `apply`, `cases`, `mp`, `generalize`,
`at` in order (0 through 7). Hypothesis slots are one-based. Splitting
saves the context and index ancestry for each child, not the global fresh
counter. Generalization introduces the next index. Specialization requires
a live ancestor and an in-range row.
`lInst` replaces every placeholder in a generated body without nested
binders or free indices. Finish requires an empty goal stack.

`l_id` proves `(forall x. P[x]) -> (forall y. P[y])` by
`intro; generalize k; at 1 k; exact 2`. `l_demo` proves `(A & (A -> B)) -> B & B`.
`l_no_floor_leak` and `l_no_leak` rule out all wires for `(A -> A) & A`
and `(forall x. A) -> ((forall y. A) & A)` using an empty index domain.
A sibling's hypothesis or fresh index cannot be reused.

## Affine arithmetic

[affine.form](../bootstrap/affine.form) compares straight-line immediate
loads and adds against a sum of literals and **initial** registers. Both
operands are read before writing, even on aliasing. The header `[n,m,d]`
counts instructions and terms and selects output `d`. It precedes `n`
records (`[0,dst,v,0]` or `[1,dst,a,b]`) and `m` terms (`[0,v]` for a
literal or `[1,i]` for input `i`). Both counts are positive,
`n <= 2^17`, `m <= stripped bytes <= 2^17`, registers are 0 through 26 and
literals are unsigned 64-bit words.

The origin fixes the constant. One unit per register fixes every coefficient.
Point 27 writes outside both banks, so it represents zero only because of
the register bound. Saturating subtraction requires comparisons in **both**
directions. `AffineReject` shows why no point can be omitted.

* [ModAffineFrame](../FormLang/ModAffineFrame.form): `ma_sound` and
  `ma_accepted` give the same unique bounded result on every generated
  bank **modulo 2^64**, reducing both sides without fit assumptions.
  `ma_complete` proves the converse for the probes. `ma_examples` covers
  overflow on either side. `ma_mutation` detects an extra input summand.
* [AffineFrame](../FormLang/AffineFrame.form): `af_exact` starts with
  exact natural comparisons. `af_accepted` requires every intermediate
  program write and partial sum at the probes to fit. Word execution on
  another input needs its own range evidence for an exact interpretation.
  Doubling `2^63` wraps even though doubling every unit fits.

Save this as `Wrap.form` and run `./form --check Wrap.form`. It passes
`by affine` but is false over naturals. Adding `+ in26` to the right side
should fail.

```text
L 26 0
theorem claim : out26 = 18446744073709551615 + 1 by affine
```

## Lazy delta in the native checker

[The checker](../bootstrap/term.form) keeps definitions folded until
conversion needs them. For example, `def big : Nat := pow2 n47` need not
materialize its unary normal form. Forcing the entire number can still
exhaust a declaration's budget. Diagnostic 301 means incomplete checking,
not a refutation. [Budget tests](../scripts/test-form-budget.py) cover
both outcomes.

### Closed constructor comparisons

When one side is a literal constructor, `wh_left` or `wh_right` can
compare the head of a closed expression to it. The reducer delays
arguments in environments and shares demanded global applications within
this comparison. It uses two scratch spaces above the immutable nodes.
It does not compare closures for equality. Unsupported heads, indexed
iota and scratch pressure go back to ordinary comparison, which can also
share repeated applications of the same function.

On a first attempt, the initial trial normally spends at most 500,000
fuel. After 16 distinct first demands for folded global applications it
can continue under the declaration limit. Inside a choice the trial is
at most 200,000 and cannot spend the enclosing choice's reserved fuel.
A retry removes the trial limit, not the declaration limit. These choices
affect work and completeness, not the required return test.

[The build check](../scripts/check-kernel-head.py) quotes all 12,980 rows
of module 11 from the rebuilt ISA bundle, including the code on either
side of the reducer. A relocation probe must reproduce every row after
removal of the probe prefix. Form checks these properties:

* For [every `prAction` successor](../FormLang/KernelHeadAction.form) in
  the 1,144 rows from `wh_left` up to `wh_answer`, control stays in that
  region or goes to `wh_answer`, `wh_drop` or `lazy_spines`. No direct
  jump to the success continuation `lazy_pop` is possible there.
* At [the 27-row guard](../FormLang/KernelHeadGuardRows.form), success
  requires zero arguments, the target node pointer and the stack pointer
  at the saved globals boundary plus one, with word arithmetic. It restores
  `k` and `arg`. On mismatch [the seven-row fallback](../FormLang/KernelHeadReturn.form)
  also restores `node` and returns to `lazy_spines`. RAM is preserved from
  guard entry through either return.
* For any [walk of the installed program](../scripts/kernel-head/HeadExecution.form)
  starting in the prefix, the first PC below `wh_left` can only be
  `lazy_spines` or `lazy_pop`. For [both entry points](../scripts/kernel-head/HeadLinked.form),
  a first return to `lazy_pop` implies a strictly earlier visit to
  `wh_answer` on **that walk**. All three comparisons hold at that visit,
  and the returned RAM, `k` and `arg` agree with that guard state and its
  saved operands. There is no bound on how many prefix steps precede it.
  The gate checks both proofs against an [independent statement](../scripts/kernel-head/HeadClaim.form)
  written in terms of `prWalk` and the register and RAM values. A theorem
  name by itself does not establish either claim.

These return properties do **not** establish termination, that all heap
records are well formed, that collection preserves the candidate,
or that it really is a reduct of the original term. The reducer remains
part of the trusted checker. The [rebuild](../scripts/check-lean-free.py)
and [release](../scripts/check-release.sh) gates require this evidence.
[Mutation tests](../scripts/test-kernel-head.py) exercise stale source, a
bypass, corrupted comparison and restoration, a shifted entry, reversed
visit order and substitution of `Truth`. [Conversion tests](../scripts/test-form-head.py)
exercise constructor mismatches, fallback and shared replay.

### Rules

1. *Folded constants.* A global action for a `def` pushes the constant
   node `C g`, not its value. Terms stay beta normal. Iota fires during
   construction only when the major is already constructor-headed.
   Inductive, constructor and recursor globals still push their native
   nodes.
2. *Opaque theorems.* A theorem's value is never unfolded. Its type is a
   Prop, and conversion already uses proof irrelevance, so no rule can
   observe the body. This removes the cost of instantiating a lemma at a
   huge argument (`noptw_pt`).
3. *whnf.* Head delta, then beta, then iota with the major forced. whnf is
   used where the kernel needs a shape: Pi for application, Sort for
   binders and commits, constructor for iota.
4. *Conversion.* Pointer equality first, which is still the common case
   (75-85% of calls in the corpus). Then same head with pairwise argument
   conversion, skipping proof arguments. Then unfold the head whose global
   index is larger, since index order is a valid definitional height.
   Then whnf both sides, then eta. Proof irrelevance and the level rules
   are unchanged.
   *As implemented* (bootstrap/term.form): the lazy pairwise pass compares
   same-kind binders (Pi tags 2 and 6, lambda 3) componentwise and is
   capped at 10000 steps per conversion. On a mismatch or at the cap it
   falls back to one full delta normal form of both sides (memoized per
   node), then the usual eta and proof-irrelevant comparison. Before that
   fallback it peels binders of the same kind with pointer-equal domains
   off both sides. A normal form keeps its binders, so the bodies are
   convertible exactly when the binders are, and the later comparisons
   don't depend on the context. Without the peel, a shared hypothesis
   such as `hf : Fit64 ..`, whose type unfolds to a unary 2^64, was
   normalized as part of the whole statement and ran out of budget
   (kq_repro q1). The peel needs the same binder on both sides. A folded
   expected type (`FFrame F m t`) against the Pi of a lambda is unfolded
   and peeled only on the retry after an exhaustion: always doing so
   fixed that shape (ZzRacG budget to pass) but made X86Ex 2.4x slower,
   because the peeled bodies lose the folded side's memoized normal form.
   Two sides with the same recursor head first try the restricted major
   reduction below. If comparing them then fails, a lazy choice point
   retries reducing every major chain, so `mmem (xm (xset T GP b)) p`
   against `mmem (xm T) p` reduces both outer majors and keeps the shared
   `T = tPu t0` folded instead of normalizing it (zz_fr stated directly:
   budget to 3.6 s, X64AbiW 6.1 s to 3.6 s). Reducing every major
   eagerly made X86Ex 5x slower. A failing same-recursor comparison
   unfolds both sides under its own 1M fuel floor before the nf
   fallback; unbounded, that made KResetCheck 2x slower (9 s to 18 s).
   Choice points nest one per recursor level, but not inside a
   same-args choice point, whose head unfolding is the cheaper recovery
   (nesting there made X86Ex 2x and RamReplayLoop 10x slower). At most 8
   backtrack per declaration: uncapped, forcing `pow2 n47` exhausted in
   83 s instead of 1.5 s.
   Regressions and mutants (no peel, no domain check)
   are in scripts/test-form-budget.py. Folded majors of an over-applied
   recursor (`execL (x1 i) t`, major at the recursor's arity, not last)
   are found on the give-up path when the major's value is lambdas over a
   constructor, so one unfolding contracts iota. Previously the last
   argument was followed, missed the major, and the fallback normalized
   all 18 xiRec minors (orangutan's zzg: 4.4 s to ~0). Deeper majors are
   left to the memoized normal form: unfolding them lazily made BinNat's
   `bin_sub_128` by decide 3.6x slower. The peek also accepts a major
   whose value is a partial recursor application (like `pushL`) when the
   argument that becomes that recursor's major is a constructor, on both
   the argument and binder paths, so `pushL (xrcons r L)` contracts
   instead of the last argument being followed (orangutan's push_cons:
   11 s to 0.4 s, X64AbiB 25 s to 3 s). Accepting lambdas over a
   constructor on the argument path too made X86Ex 3.4x slower.
   Regression push_cons and the binder-path-only mutant are in
   scripts/test-form-budget.py. A first cut
   normalized arguments call-by-value with a lazy head; it overflowed the
   rewrite stack on long runs (XpsPage) and was removed. Unshared lazy
   unfolding under binders past ~10^5 steps cost more than the memoized
   normal form (VPolicy 15 s capped against 89 s uncapped, XpsOs 301).
   *Choice points and folded majors* (fixing orangutan's ps_hs1 at a
   closed `K = val KBASE`). Matching a shared unfoldable head used to
   commit to its arguments. `add (add K M) 8` against
   `add K (mul 8 (succ R))` then compared `K` with `add K M`, which can
   only fail by evaluating `K`, and the delta-normal fallback forced
   2^47 too. Now a same-head pair under an unfoldable head pushes a choice
   point. If its arguments fail, the checker backtracks and unfolds the
   head instead. The branch has its own fuel floor (4M below the fuel at
   entry, when at least 8M remain). Exhausting fuel, heap or the rewrite
   stack inside a branch backtracks to the innermost choice point (9949)
   rather than failing the declaration. A pair headed by a recursor
   follows its last argument through recursor applications. If that
   chain ends at a folded definition, it unfolds that one and rebuilds
   the chain with intern, so iota fires on the new constructor. It does
   this before comparing arguments and before giving up on distinct
   rigid heads. Every step preserves conversion, so backtracking affects
   only completeness. Regression: `test-form-budget.py` `choice()`
   (2^47 cases, a still-rejected wrong variant, and a mutant without
   the choice point, which must exhaust).
5. *Head-only force to Pi.* When an application's function type must be
   a Pi, `force:` unfolds only the head global and re-applies its
   arguments through intern (result 33, `force_apply`). Only a stuck head
   falls back to the full delta normal form `force_nf`, which on
   orangutan's X64AbiS `r0G` exhausted after 165s and now checks in
   about 28s. Regression: `test-form-budget.py` `force_head()` (two
   checks, a wrong variant, a mutant that always uses `force_nf`).
6. *Call-by-need majors.* A forced recursor major is put in strong normal
   form, memoized per hash-consed node. Without this, whnf leaves the
   major's arguments folded and each later iota step re-unfolds them.
   That call-by-name duplication made lazy cost 2.7x eager on Tso
   (8.05M against 2.95M, with 360k unfolds). With the memo, Tso costs
   325k.
   *Closed delta misses.* For a closed application with folded globals,
   `memo_head` can unfold a transparent head and reapply the original
   arguments through `intern` before normalizing the body. For an exactly
   saturated native recursor with at least one family parameter, `memo_major`
   tries the closed major containing folded globals first. Arity here is
   parameters + motive + constructor cases + major. If the major changes,
   `memo_reduced` rebuilds the application through `intern` and resumes
   normalization. An unchanged major, partial or oversaturated application,
   or parameter-free family uses ordinary child traversal. In particular,
   nested `Nat` folds can share the normalized spine. The enclosing frame
   retains the original `(node,sub,cut,lift)` key until `remember` stores a
   completed result. This changes reduction order, not the conversion rules,
   key or fuel limits. [Budget tests](../scripts/test-form-budget.py) check
   both `MyersGates.mo_tab` and the [closed diagram scores](../FormLang/DiagramSamples.form).
   These regressions do not prove the native implementation correct.

   *Iota memo.* Every iota contraction built by intern is memoized per
   (recursor spine, major, tag) in the rewrite memo slots. Iota passes
   the recursive result eagerly, so without the memo `leb k n` (whose
   step ignores that result) cost binomial(n, k): `Lt three n260`
   exhausted, while with the memo it checks in milliseconds. Regression:
   `test-form-budget.py` `iota_memo()`, including a mutant without the
   memo, which must exhaust.
7. *Budget.* Fuel resets at each commit. Interned nodes outlive
   declarations, so the heap stays shared. After any allowed backtracking
   and [retry](#per-declaration-budget), running out of fuel, heap or
   stack reports 301. It cannot serve as evidence of a false claim.

### Invariants that change

* *Normal form.* Before: every node is beta/iota normal with no globals.
  After: beta normal, iota normal at constructor-headed majors, and globals
  may appear folded. Two convertible terms no longer have to share a
  pointer, so pointer equality becomes a fast path rather than the decision
  procedure. It stays sound because equal pointers mean equal terms.
* *Hash consing.* Unchanged. `C g` is one more interned tag with no free
  indices.
* *nf memo key.* The key is a node. A node carries its de Bruijn indices.
  Contexts give types only and never values (there is no local `let`), so
  the normal form doesn't depend on the context. A shifted term is a
  different node with its own entry, and lift commutes with nf. The
  environment is append-only and immutable, and a node can only mention
  globals interned before it. New definitions or inductives therefore never
  change an existing node's reduct, and the memo needs no invalidation.
  This depends on constructors after `%rec` staying rejected, which becomes
  a stated invariant with a regression test.
* *whnf memo.* Same key and the same argument.

### Soundness

The intended argument for beta-delta-iota-eta conversion with proof
irrelevance is that reducts preserve definitional equality and structural
comparisons only accept convertible terms. This is not yet a refinement
proof of the entire implementation. Open obligations in Form include:

* each reduct is definitionally equal to its source (delta by the stored
  value, iota by the existing recursor rule);
* a memo hit returns the value the computation would have returned,
  using the key argument above;
* folding is conservative: `nf(C g)` equals the eager value of `g`, so
  every accepted eager declaration has a lazy acceptance with enough fuel.

### RAM refinement impact

`RamKernelLinked.form` (51 lines) relates the decoded action stream to the
typed terms at the actual pointers of each row. Three parts change:

* the meaning of a pushed global (a constant node, not its value);
* the commit postcondition, which now has to justify the conversion
  through the new procedure rather than through pointer equality;
* fuel accounting, because of the per-declaration reset.

`rk_sim`, `rk_prefix` and `rk_finish` keep their shape. Each needs a new
case for `C g`, plus a proof that the conversion routine refines rule 4.
The RAM proof and the kernel change land together, and the build must
reject a stale ledger.

### Risks

* *Strong nf of a forced major.* When iota really needs `pow2 n47`
  reduced, any strategy builds 2^47 successors. That gives 301, never
  acceptance, and a regression test covers it. Majors whose whnf is cheap
  but whose nf is huge (`succ (pow2 n47)` under a head-only match) would
  blow up under rule 5. The fallback is whnf first, normalizing an argument
  only when iota substitutes it into a minor. Both variants are to be
  measured.
* *Unfolding order.* The height heuristic can pick the wrong side, as in
  `f (g x)` against `h y` where `h` unfolds to `f`. Fuel bounds the cost.
  Completeness then relies on whnf of both sides after the heuristic
  fails.
* *Self-conversion of folded terms.* This is now free (pointer equality).
  The eager kernel paid the full normalization up front.

### Measurements (proto fuel, eager → lazy with call-by-need majors)

These are historical numbers from the [prototype](../experiments/lazy-delta/proto.py)
on term frames. Its fuel unit is not the native checker's. The prototype
is not used by the build.

| case | eager | lazy | note |
|---|---|---|---|
| BinNat | 822k | 190k | |
| TsoModel | 369k | 44k | |
| Tso | 2.95M | 325k | eager-only lazy: 8.05M (rule 5 is needed) |
| TsoFence | 4.15M | see Tso | all accept in both modes |
| X86 (cab963f2) | 8.66M, 20.8 s | 1.45M, 3.3 s | |
| `def big := pow2 n47` | blows up | 1.9k | |
| `e9 : N := 1000^3` (BinNat, 1e9) | 52.0M (over 48M) | 257k (with BinNat) | rebuilt from rhino's KResidentRateBucket note |
| camel z1 prefix (NatBulkCopy) | 2.71M | 425k | z1 fails only from cumulative fuel |

### Acceptance

Each row must check, or give the stated result, on the production
kernel. The full corpus and every test suite must pass, three generations
must be byte-identical, and the audit must pass.

* `def big : Nat := pow2 n47` and `theorem self ... P (pow2 n47) := h`
* KBASE `:= hk` case (orangutan), `val KBASE` statements
* BinNat at 1e9: `e9`, `nsub e9 c10`, `nmul p8 e9` by decide
  (KResidentRateBucket, KBootPages 2^63)
* camel `z1` at the end of ZzCamelRepro (both the `Eval` and `bcInv` forms)
* X86: `walk_example*`, `ad_plain_loses_store` (concrete decide),
  `noptw_pt` (`st_some_gen PT`), the Snapshot section (KBASE+PT+p)
* a declaration over its own fuel limit still reports 301
* forced `natRec` over `pow2 n47` reports 301, not acceptance
* a constructor after `%rec` is still rejected

## Closure capacity

As implemented in bootstrap/imports, compile, module and parse. An import
closure holds at most 1048576 source bytes (error 305), each file at most
131072. Four derived tables have their own caps and errors, so a closure
under the byte cap can still be refused with a named reason:

| Table | Cap | Error |
| --- | ---: | --- |
| Expanded proof jobs (host 1000000..2100000) | 1100000 words | 306 |
| Module name trie (six words per node) | 957624 nodes | 307 |
| Term tokens (three words each) | 699999 | 308 |
| Term name trie (four words per node) | 786432 nodes | 309 |

`scripts/test-closure-limits.py` reaches each error, checks a closure
just over the old 786432-byte cap, and removes each bound check in a
mutant to confirm the message is lost.

Open:

* A 1.5 MiB closure needs a host memory redesign. Expanded jobs must stay in
  host [1000000, 2100000) below the ISA copy, and every other host window
  of that size is used by modules that run after compilation.
* Option B, not started: remove the per-stage 16 Mi-word window ceiling
  with segmented or streamed source and term buffers, so closures beyond
  the hard maximum of about 1.8 MiB fit. It is the only route toward 4 MiB.

Known failure: `scripts/test-proof-replay.py` stops in `cross_build`
because `bootstrap/zero/monitor.hex` exits 1 on the cold tree. The same
monitor run on an extract of 5d763b65~ (`git archive`, with `core/`
programs copied in) also exits 1, so the failure predates the cap change.

## Per-declaration budget

As implemented (bootstrap/term.form). Every commit resets `fuel` to the
per-declaration limit [9933]. There is no frame-wide cap, so the import
closure spends no budget of later declarations. Collection charges no
fuel. A lazy choice ([9949] nonzero) backtracks first. Otherwise an
ordinary declaration ([9946]=0) gets a retry even on a clean heap.
The kernel sets [9945] and [9966], restores the saved stack and floor,
collects, and rechecks from the first action [9943] with fresh fuel.
The second attempt can peel folded binders and is not subject to the
short head trial. Native inductive registration is not replayed. Folded
constants (10,g) live in 4096 buckets at 42770 + g mod 4096.

What is and is not determined (status):

* Retry reuses actions in the stream. The collection results
  (`heap_root`, `ram_collect_term`) concern decoding in the RAM model,
  not a full instruction-level proof of the live retry path.
* Observed: after collection the live set is the hash-consed closure of
  the environment, a function of the environment alone. Its slot order
  follows allocation history, so chain walk positions, and hence fuel,
  may differ by a small amount between histories. `test-form-budget.py`
  checks `X64Proof` (camel's compiler glue from `cb_post` on, after its
  import closure) both as written and after a garbage-heavy declaration.
  Both must check.
* Fixed: a retry used to keep the binder floor of the abandoned attempt,
  so a declaration that ran out inside a binder was re-checked on a
  shifted operand stack and could be rejected as ill typed.
* Invariant (checked): each declaration start saves `sp` (9947) and
  `floor` (9948). An exhausted attempt restores exactly those values,
  and before the retry's first action the checker asserts that `sp` and
  `floor` equal them. If they don't, the checker aborts with its own
  verdict, "checker bug, retry stack differs from declaration start"
  (term code 3, driver 12006 = 7, host message 302). It never reports
  that as a refutation or as exhaustion. A mutant that restores `sp + 1`
  must produce this message in `test-form-budget.py`.
* OPEN: exact history independence of exhaustion. It needs the bucket
  table below, which makes the chain an environment-only function
  modulo order, plus a fuel charge per chain step that is order-free
  (charge the bucket length, not the position).
* Checked together in [X86Ex](../FormLang/X86Ex.form): `walk_example_2m`,
  `walk_example_1g` and `walk_example_xd_pk` use padding-aware binary
  equality on the actual walk. `noptw_pt_native` uses the symbolic bound
  `Le (val PT) (val a)` rather than expanding the page address.

### Hash bucket table (design)

Today a node is found by walking a chain hung off one of its children,
so lookup cost grows with how many live nodes share that child (numerals
and `Nat` are shared by almost every theorem type). Replace it with
`B = 2^16` buckets at a fixed base, indexed by

    h = ((tag*33 + a)*33 + b) mod B

`x*33` is computed as five doublings plus `x` (`+` only), and `mod B` by
subtracting the top bits, which `Sys` can do with a fixed sequence of
compare-and-subtract of `B*2^k` for k = 15..0 on 32 bit field values
(fields are below 2^32). Record field `+3` becomes the bucket link, the
head lives in the table, and collection rebuilds the table during the
ascending reindex as it already does for the constant buckets.
Obligations in Form: `ri_lookup` over the table head instead of a child
head (RamIntern), table rebuild in `ram_link_sweep`, and a rejection
test with a forced collision. Expected effect: expected chain length
`live/B`, independent of sharing.

## Trust boundary

The Form proofs above concern checker models. They do not derive their
premises from an exit status. Separately, the [Lean host proof](M1-IO.md#proof-checking)
connects the [cold core](M1-IO.md#ordinary-linux-command) ELF command’s
mounted sources, actual proof jobs,
[staging](../bootstrap/proofs.form), instruction traces, heap and first-failure
behavior. It is not a proof of every CLI mode or an equivalence between
two kernels. An incomplete instruction or arithmetic audit gives a physical
prefix, not a refusal or an acceptance.

For the live image, [LiveHost.execute](../FormLang/Machine/LiveHost.lean)
relates generated module bodies to modeled x86-64 execution under the
[machine contracts](MACHINE-PROOFS.md). It does not transfer the cold
command’s control flow or checker soundness to the production frontend.

[Installed truth](../FormLang/Stage2/LinuxStartTruth.lean) relates the raw
term declarations to their checked witnesses in a fixed nontrivial model,
conditional on explicit size bounds for the universe hierarchy. This is
relative soundness for the core, not unconditional consistency. The bounds
are hypotheses, not new axioms.

[checkedBuild](../FormLang/Stage2/ProofUnifiedReceipt.lean) combines exact
live image verification with a core receipt for the resolver’s ordered
import closure, transcript and scalar or vector ELF. [Proof replay](../scripts/ProofReplay.lean)
checks both source mounts and images, reconstructs the closure from captured
bytes and checks the artifact or a nonempty proof-only transcript. It models
complete reads, not the process’s actual descriptors.

[Term replay](../scripts/test-term-replay.py) compares explicit library frames
from RV64 with a syntax oracle and independently checks raw witnesses in Lean.
It also tests selected hosted exports and corrupted frames. Checking an
expanded term does not verify that production imports, typed tactics,
structures or inductives elaborate to the intended statement. The core
execution theorem does not transfer to the changed frontend.
No check promises enough fuel or space for an arbitrary declaration.

For separate RV64 observations with Python 3, `bootstrap/native.elf` and
`qemu-system-riscv64` on `PATH` (or set `QEMU` to its path), run:

```sh
for rule in term logic affine; do
  python3 "scripts/test-$rule-native.py" || exit 1
done
```
