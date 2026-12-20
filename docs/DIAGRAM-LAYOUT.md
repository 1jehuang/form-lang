# What makes a good flowchart?

The [Form renderer](MERMAID.md) treats legibility as a requirement, not a
preference. Two arrows a unit apart can score just as well as two farther
apart, yet their heads overlap. A penalty could still let the bad drawing
win. A hard spacing rule excludes it.

There are two different layout guarantees. The renderer compares against its
**ranked proposals** on every successful reading. A **global** certificate
compares against every legible plan for the graph, without a rank, router,
turn or canvas bound. Build and Retry have both guarantees. A three-node
[shortcut](#when-ranked-is-not-global) shows why one does not imply the other.

## 1. Preserve the message

Read a flowchart program, not a screenshot. Resolve references by ID, not by
visible text. Keep distinct nodes with identical labels, isolated declarations,
parallel arrows, captions, direction, cycles and loops. Consume the whole
input. Text is data, not markup. The [static SVG grammar](../FormLang/DiagramSvg.form)
paints edges, captions and nodes in three layers, each in graph order. It has
no scripts, HTML or network requests.

## 2. Make invalid drawings ineligible

The [graph](../FormLang/DiagramData.form) fixes the shapes, labels, edge
occurrences and direction. In the [integer geometry](../FormLang/DiagramGeometry.form),
positions are centers and sizes are half-extents. One grid unit is four CSS
pixels at the declared size. All tests below use the **final orientation**.

[`DValid`](../FormLang/DiagramCheck.form) requires a positive canvas, one
prescribed box per node and one path per edge occurrence. Each path has at
least two points, starts and ends on the correct boxes and uses nonzero
orthogonal legs. All points and used boxes fit. Boxes are separated, legs
avoid open node interiors, caption centers lie on their own wires and other
wires avoid open caption interiors. This alone allows a wire to graze a label
or run along a node boundary.

[`DLegible`](../FormLang/DiagramProblem.form) requires `DValid` **and** all
eight of these guards. `d_legible_iff` proves equivalence in both directions
with the executable test.

| Guard | Requirement in grid units |
| --- | --- |
| [Frame](../FormLang/DiagramFrame.form) | Node and visible caption boxes and all wire vertices stay at least 1 inside the canvas. |
| [Panels](../FormLang/DiagramPanels.form) | Every pair of node or visible caption boxes has a gap of at least 3 on some axis. |
| [Simple paths](../FormLang/DiagramSimple.form) | Consecutive legs switch axes. Nonadjacent legs of one wire cannot touch, cross or overlap. Inserting a vertex cannot hide a crossing. |
| [Captions](../FormLang/DiagramCaption.form) | A host leg runs through the center and extends at least 3 beyond both ends of the caption. Other legs, even on the same wire, stay at least 2 clear. |
| [Boundaries](../FormLang/DiagramBoundary.form) | Enter and leave normally. Use flat sides, inset 1 from square corners and 2 from rounded corners, or cardinal points on diamonds, pills and circles. Allow 3 for a head, 6 for two heads on one leg. Keep elbows and unrelated tracks at least 2 clear of nodes. |
| [Docks](../FormLang/DiagramDocks.form) | Endpoints of different wires either coincide or differ by at least 3 on some axis, including plain ends. |
| [Joins](../FormLang/DiagramJoin.form) | No identical paths. Coincident elbows must have the same preceding or following vertex. Two unrelated turns must not look like a single `+`. |
| [Stems](../FormLang/DiagramStem.form) | Overlap is allowed only from a common start or into a common end, for at least 2 units. No opposite use of a shared rail. |

These are rules about centerlines and envelopes, not a rasterization theorem.
For example, dock pitch allows for the 2.4-unit marker width. It does not prove
that every glyph in every font will look right. See [geometric counterexamples](../FormLang/DiagramLegibilityTests.form)
and [preference tests](../FormLang/DiagramIntentTests.form).

## 3. Rank only eligible drawings

Minimize [`dObjective`](../FormLang/DiagramIntent.form) **lexicographically**.
The first unequal coordinate decides. A shorter wire cannot buy a crossing,
and shrinking the canvas cannot buy a lost margin.

| Position | Cost | What is counted |
| ---: | --- | --- |
| 1 | Against flow | Directed edges with less than 1 unit of progress between the facing box edges on the declared axis. |
| 2 | Shared runs | Pairs of collinear legs with positive overlap. |
| 3 | Shared units | Sum of the lengths of those intersections, not the union of the ink. |
| 4 | Proper crossings | Perpendicular legs meeting strictly inside both. Endpoints and T contacts do not count. |
| 5 | Bends | Heading changes. Every interior vertex of a legible path is a turn. |
| 6 | Short gaps | Directed edges with less than 16 units of progress, including those counted in position 1. |
| 7 | Wire length | Sum of Manhattan lengths of all legs, including shared parts on each wire. |
| 8 | Missing padding | Nodes with less than 8 units to any canvas side, counted once per node. |
| 9 | Extent | Width plus height, not area. |

Positions 1 and 6 count non-loop, single-headed arrow occurrences. A plain
line or a double-headed link imposes no preferred order. Positions 2 to 4
compare all pairs of legs for each unordered pair of distinct wires, not just
distinct endpoint pairs. On an exact tie the first eligible proposal wins.
The [scan](../FormLang/DiagramScan.form) can skip a geometry check when the
incumbent is already no worse. It never accepts an unchecked challenger.
[`d_price_exact`](../FormLang/DiagramIntent.form) relates the implementation to
these measurements using [shared lengths](../FormLang/DiagramInk.form) and the
[fused five-coordinate scan](../FormLang/DiagramScore.form).

## 4. State the alternatives

[Ranking](../FormLang/DiagramRank.form) peels all remaining sources at once,
ignoring self-loops for this step. If none exist it takes one pending node,
preferring the first reached from a placed node, otherwise the first in index
order. Each node appears once. For graphs admitting increasing heights on all
non-loop arcs, [`drk_forward`](../FormLang/DiagramRankOrder.form) puts each
such source in a strictly earlier rank. This is not a claim about the final
position of every node or monotonicity of every wire.

Let `N` be the product of the factorials of the rank widths. The [budget proof](../FormLang/DiagramBudget.form)
shows that saturating at 25 gives the right decision:

- **N ≤ 24:** try the compact router on every combination of [within-rank permutations](../FormLang/DiagramOrders.form).
- **N > 24:** try the original order and two [first-contact sweeps](../FormLang/DiagramSweep.form),
  one from each end. The three orders can coincide.
- **Both:** append one outside-track plan of the original order with a separate
  lane per edge occurrence. It faces the same checks. It is not the reserve.

The [router](../FormLang/DiagramRoute.form) maps an order to a drawing, not to
all possible drawings. It can slide docks along flat faces, separate parallel
lanes and use a short return between ranks. For suitable three-way branches
it can [stagger a bank](../FormLang/DiagramPleat.form): recess the middle
panel, feed it through the gap between the wings and approach the next node
from three sides. A terminal that feeds the entry can fold upstream with an
outside return. Sizes and tracks come from the graph, not example coordinates.

[`DAlternative`](../FormLang/DiagramSolve.form) describes the family without
calling the selector. [`d_candidates_iff` and `d_solve_iff`](../FormLang/DiagramMinimum.form)
connect the implementation to the relation and the first eligible minimum.
[`d_every_order`](../FormLang/DiagramOptimal.form) gives the small-space
comparison for every permutation whose compact drawing is legible.

If and only if no ranked alternative is legible, use the [constructive reserve](../FormLang/DiagramFallback.form).
It assigns separate cells to nodes and edge occurrences and routes outside
the band. [`d_witness_legible`](../FormLang/DiagramReserve.form) proves all
guards for every safe graph, including loops and parallel edges. On the reserve
the [ranked comparison](../FormLang/DiagramPicked.form) has an empty domain,
but the [legibility proof](../FormLang/DiagramChoice.form) is substantive.
Checker exhaustion never authorizes fallback.

## 5. Check concrete diagrams

| Input | Grid | Objective in the order above | Evidence for this layout |
| --- | --- | --- | --- |
| [Tiny](../examples/mermaid/tiny.mmd) | 40 × 56 | `(0,0,0,0,0,0,16,0,96)` | [Global](../FormLang/DiagramGlobalSamples.form) |
| [Retry](../examples/mermaid/retry.mmd) | 124 × 44 | `(1,0,0,0,3,1,99,0,168)` | [Global](../FormLang/DiagramRetrySample.form) |
| [Build](../examples/mermaid/build.mmd) | 71 × 163 | `(1,1,2,0,4,1,334,0,234)` | [Global](../FormLang/DiagramBuildSample.form) |
| [Labels and loops](../examples/mermaid/labels.mmd) | 91 × 62 | `(1,0,0,0,7,1,237,0,153)` | [Measured](../scripts/test-diagram-svg.py), no global claim |

The grid sizes are observations. [`DGlobalResult`](../FormLang/DiagramResult.form)
requires a reading of the literal bytes, unrestricted optimality of **the plan
actually selected**, successful emission and a checked SVG for that input.
It does not require unique coordinates. [`d_chain_global`](../FormLang/DiagramGlobalSamples.form)
also covers `graph TB; A-->B-->C` and its `BT`, `LR` and `RL` variants. The
[Retry](../FormLang/DiagramSampleReport.form) and [Build](../FormLang/DiagramSamples.form)
reports require ranked winners, not just successful fallback. Their searches
have 2 and 12 compact orders, hence 3 and 13 proposals respectively.

### Why four turns and 334 units for Build?

In the [emitted diagram](../examples/mermaid/build.svg), *Fix* is above
*Build*. The *No* path alone runs against the declared direction. The two
exits from *All pass?* share `(38,127)` to `(38,129)` before parting.

1. A directed cycle forces a progress failure. Five incident arrows at four
   cardinal docks force a shared run. The stem rule forces at least two
   shared units. These are [graph and port bounds](../FormLang/DiagramBuildFamily.form),
   not facts about the twelve orders.
2. At the earlier ties [four turns are necessary](../FormLang/DiagramBankFloor.form).
   At four turns and the minimum short-gap count, the feeders are straight,
   the decision receives from north, west and east, and both exits leave south.
   The two side approaches cost one bend each and the return costs two.
3. The [geometric bounds](../FormLang/DiagramBankMeasure.form) force at least
   59 units from the bottom of Build to the top of the decision. The two-edge
   branch entering from the north costs at least 47 and each side branch at
   least 60. The return rail must be at least 24 from the decision center, so
   the dogleg costs at least 135. Add 16 each for decision to Ship and Fix to
   Build: **47 + 60 + 60 + 135 + 16 + 16 = 334**.
4. At equality in length and with all nodes padded, width is at least 71 and
   height at least 163. Thus the final coordinate is at least **234**. These
   are conditional bounds, not independent minima for arbitrary drawings.

[`d_bank_floor`](../FormLang/DiagramBankOptimal.form) uses the specified
feedback topology, node sizes and component bounds. [`d_build_floor`](../FormLang/DiagramBuildFloor.form)
discharges the premises for each reading of Build. `d_build_global` combines
that floor with the measured winner. It does not import the [independent rivals](../FormLang/DiagramBuildRivals.form).
[`d_build_compare`](../FormLang/DiagramBuildCompare.form) proves separately
that every optimum ties Tight and beats Clean. Clean ties through position 6
but uses 380 wire units. Its wider channels and more symmetric wings illustrate
a design choice: the objective does not separately reward visual symmetry.

### When ranked is not global

For a ranked optimum, [`d_global_iff_covered`](../FormLang/DiagramGlobal.form)
requires exactly this additional fact: for each legible plan there is a
legible ranked plan no worse than it. Enumerating all orders need not do that.

Consider `graph TB; A-->B-->C; A-->C`. Each rank has one node. The compact
layout centers them and bends the shortcut twice around B. Moving B three
units right opens a straight lane at `x = 9`, two units clear of its left
edge. The other two arrows can stay at `x = 20`. This saves both turns but
gives up perfect center alignment. [Form proves](../FormLang/DiagramShortcutTests.form)
that the search is exhaustive over orders and emits a checked ranked winner,
that the shifted alternative is legible and that the winner is **not** globally
optimal. This refutes a universal claim about this router, not the possibility
of a better router.

## 6. Price the selector, not the whole renderer

[Count proposals](../FormLang/DiagramProposalCount.form) before filtering,
including duplicates: `n = N + 1` when `N ≤ 24`, otherwise `n = 4`. The
[query model](../FormLang/DiagramOracle.form) gives each slot an independent
eligibility bit and a price vector. A decision tree may adaptively test a bit
or compare two prices, even before testing eligibility. It must return some
eligible minimum, or none exactly when none exists. Rivals need not break
price ties the same way as the production selector.

- [`d_probe_run` and `d_probe_cap`](../FormLang/DiagramMinimax.form) connect
  the [tree built from the actual selection driver](../FormLang/DiagramProbes.form)
  to `dSolve`. It uses at most `n` probes and `max(0,n-1)` comparisons on
  the chosen path, hence at most **25 and 24** for the renderer.
- For every correct rival, [`dq_joint_lower`](../FormLang/DiagramAdversary.form)
  exhibits an input forcing **both** bounds at once. So `d_query_minimax`
  gives the exact worst-case cost `f(n, max(0,n-1))` for every nondecreasing
  natural-valued price `f` on the two counts.

The adversary uses arbitrary tables, not necessarily realizable geometry.
This does not price proposal generation, work inside a test or comparison,
SVG writing, checking, memory or elapsed time. It does not prove native
runtime optimality or [release approval](RUNTIME-RELEASE.md). See the
[reproduction commands](MERMAID.md#reproduce-the-renderer-checks).
