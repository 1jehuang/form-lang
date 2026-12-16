# Fresh nine-word distance tables in native Form

**Proved:** `NineSchedule.nine_schedule` attains 36 queries in nine rounds.
`NineOptimal.nine_optimal` proves both componentwise lower bounds for every
successful run, on each input and for every prior output. They use the same
`NinePost` contract. Check the endpoints separately to keep the proof closures
within the native checker budget:

```sh
for file in FormLang/Nine*.form; do ./form --check "$file" || exit 1; done
```

## What must be produced

`nineWords` takes exactly nine lists over a small alphabet. `NineIx` uses
nine projections, with `ix0` through `ix8` in word order. `NineGenerated`
requires generation of those nine words, not of the result of applying a
word function to arbitrary Church data. The alphabet comparison must satisfy
`DEq`. Equal words, empty words and repeated scores are allowed.

`NineDomain.NineValid` enumerates the strict upper triangle independently of
the cyclic schedule: eight keys starting at 0, seven starting at 1, down to
one starting at 7. The graph is a relation on two **addresses** and a count.
`NinePost` relates prior and final output by appending a single fresh suffix.
The *same suffix* witnesses the run and the following equivalence for all
addresses and values:

```text
(i,j,d) belongs to fresh  iff  NineValid i j and DEdit A e (w i) (w j) d
```

Only membership matters, not order or the multiplicity of identical rows.
The input `w` stays fixed. No inference about membership in the fresh suffix
is made from prior output. Equality of rows uses key transport and `EqN`,
not score equality alone.

## Witness and assumptions

`Nine.runNine` constructs the ordered list given a score function. Its four
lanes pair each text in order 4,5,6,7,8,0,1,2,3 with predecessors at offsets
4,3,2,1 modulo nine, listing each smaller index first. `nine_issue` is a
right-fold derivation over these explicit groups. `NineGraph.nine_exact`
uses individual membership witnesses in triangle order and a separate
soundness induction. It accepts a pointwise row-correctness proof.

The integrated theorem does **not** assume a correct score function.
`NineDistance.nine_distance_total` composes the 36 constructive `d_total`
witnesses by row. It supplies generated counts with `dScore` rolling traces
and scalar `DEdit` derivations via `d_correct`. `DistanceUnique.d_unique`
turns any scalar derivation at a valid key into equality with the chosen
value. Thus the converse is for every scalar result, not just for a chosen
trace. Like the distance API, the total witness is continuation-encoded in
`Prop`. This is not extraction of a standalone byte program. No new axioms,
choice principle, extensionality or checker primitives are required.

## Competitors and accounting

`NineRun` records just the finite emission trace, from the empty suffix.
A round grants four slots and discards any left over. Each emission consumes
one slot and produces one row for one query. Empty and partial rounds are
allowed. Between rounds, decisions can depend arbitrarily on inputs, earlier
rows or other information. There is no restriction on how competitors
obtain values. Even the keys and values of individual emissions are arbitrary
in the trace relation. The exact graph is imposed separately. A control step
cannot supply uncharged output. These are query and round counts, not costs
of scalar computation, SIMD instructions, clocks or hardware.

- `NineCut` derives one bag token per emission and length equal to the query
  count. `nine_cut` removes a single requested occurrence, reconstructing
  every earlier row if the match was in the tail. All demands separated from
  that key by a predicate survive.
- `NineMin` gives explicit masks for each lexicographic suffix. Each mask
  excludes the next key and holds at every later key. Charging one token at
  a time therefore needs at least 36 queries even with duplicates. Coverage
  alone suffices for this direction.
- `NineWidth` observes spare slots by testing generated prefixes with
  `ReleaseData.RNum`. It does not invert successor on arbitrary Church data.
  Induction gives `queries <= 4 * rounds`. At most eight rounds give at most
  32 slots, hence at least nine rounds are necessary. `NineOptimal` applies
  both bounds to the paid suffix using scalar totality.

## Checked controls

`NineSample` uses eight empty words and a final singleton. All 28 empty pairs
score zero and the eight singleton pairs score one, with actual rolling
traces, exact keyed table and (36,9) run. No comparison executes on an empty
source. `NineClients` checks distinct zero-valued keys and an extra paid
copy of (0,4) with unchanged graph and costs (37,10).

`NineReject` proves that any 35-row bag is insufficient and duplicating its
head cannot restore coverage. `nine_tail_bag` gives the concrete suffix
missing (0,4), starting at (1,4). It also rejects an incremented value,
35 queries for 36 rows, and 36 queries in eight rounds. `NinePrior` rules
out zero-query credit from any prior table, including an unchanged complete
one.

**Observed checker failures** in isolated copies, one change per check:

| Change | Rejected declaration |
| --- | --- |
| Replace 36 by 35 in the issue claim | `nine_issue` |
| Replace 9 by 8 in the issue claim | `nine_issue` |
| Omit the (0,4) membership witness | `nine_complete` |
| Substitute the (1,4) witness for (0,4) | `nine_complete` |
| Check `NineGraph R before` instead of `NineGraph R t` in the post definition | `nine_post` |

These negative checks exercise the interface. The lower bounds themselves
are structural proofs, not conclusions from mutation tests.
