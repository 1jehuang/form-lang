# What makes a good flowchart?

The [Form renderer](MERMAID.md) has two separate obligations: **draw the
right graph without breaking any hard condition**, then **minimize a stated
cost among admissible alternatives**. The objective is a design choice, not
a definition of beauty or an attempt to reproduce another renderer.

## 1. Preserve the message

Read a flowchart program, not a screenshot. Resolve references by ID, not by
visible text. Keep distinct nodes with identical labels, isolated declarations,
parallel arrows, captions, direction, cycles and loops. Consume the whole
input. Text is data, not markup. The [static SVG grammar](../FormLang/DiagramSvg.form)
paints edges, captions and nodes in three layers, each in graph order. It has
no scripts, HTML or network requests.

## 2. Make invalid drawings ineligible

Use the [typed graph](../FormLang/DiagramData.form) and [integer geometry](../FormLang/DiagramGeometry.form).
One grid unit is four CSS pixels at the SVG's declared size. Positions are
centers and sizes are half-extents. [`d_valid_iff`](../FormLang/DiagramCheck.form)
relates the executable test to `DValid`, quantified over the graph and plan
in the **final orientation**:

- The canvas is positive. Each node has one prescribed box and each edge
  occurrence one ordered path. All vertices and used boxes fit. Closed node
  and caption boxes have at least a one-unit gap from one another.
- Each path starts and ends at ports on its actual source and target boxes.
  Corners are excluded. Diamonds and circles require side midpoints. Each leg
  is horizontal or vertical, nonzero and clear of every open node interior,
  including its own endpoints' boxes.
- The center of a nonempty caption is on its own path. Other wires may not
  enter the caption's open interior. Empty captions need no rectangle.

The model uses geometric envelopes and centerlines. Boundary contact can be
legal. It does not model the rasterized shapes of glyphs, strokes, markers or
rounded corners. In particular `DValid` does not require a path to leave a
port along its outward normal.

## 3. Rank only eligible drawings

Minimize the following vector **lexicographically**, in order:

| Coordinate | Measurement on final polylines |
| --- | --- |
| Shared runs | Pairs of collinear legs sharing a positive-length interval, not its length. |
| Proper crossings | Perpendicular legs meeting strictly inside both. Endpoints and T contacts do not count. |
| Bends | Changes of directed heading between consecutive legs, including reversals. |
| Wire length | Sum of Manhattan lengths, in grid units. |
| Canvas | Width plus height in grid units, not area. |

For the first two coordinates take each unordered pair of distinct **wire
occurrences** once and compare all pairs of their legs. Equal-valued parallel
edges still count. No self-pairs or merging adjacent legs. A shorter wire
cannot compensate for even one extra crossing. On an exact tie the first
feasible minimum in proposal order wins.

[`d_score_exact`](../FormLang/DiagramScore.form) equates the optimized score
with `dMeasurements`, a separate sum over the points. The [order proof](../FormLang/DiagramLex.form)
and [selection proof](../FormLang/DiagramMin.form) establish comparison,
first-minimum selection and the exact condition for finding no feasible plan.

## 4. State the alternatives

[Ranking](../FormLang/DiagramRank.form) peels all remaining sources at a time,
ignoring self-loops for this step only. If none exist it takes one pending
node, preferring the first reached from a placed node, otherwise the first in
index order. Each node appears once. For graphs admitting increasing heights
on all non-loop arcs, [`drk_forward`](../FormLang/DiagramRankOrder.form)
puts each such source in a strictly earlier layer than its target. This is
about ranks, not monotonicity of every wire segment.

Fix those ranks, the [grid](../FormLang/DiagramGrid.form) and the
[routing rules](../FormLang/DiagramRoute.form). Let `N` be the **product of
the factorials of the layer widths**. The [budget proof](../FormLang/DiagramBudget.form)
shows that computing it with saturation at 25 makes exactly the right choice:

- **N ≤ 24:** try the compact router on every permutation of every layer in
  combination. [Permutation coverage](../FormLang/DiagramOrders.form) uses
  within-row split witnesses. No node may move between layers.
- **N > 24:** try the compact router on the original order and two
  [first-contact sweeps](../FormLang/DiagramSweep.form), one from sources and
  one from sinks. These three orders can coincide. This is not exhaustive.
- **Both regimes:** append one outside-track drawing of the original order,
  with a separate lane per edge occurrence. This proposal is subject to the
  same checks. It is not the reserve.

The [proposal count proof](../FormLang/DiagramProposalCount.form) counts
occurrences before filtering: exactly `N + 1` when `N ≤ 24`, otherwise four.
There are never more than 25 ranked proposals. This is not a bound on the
cost of validating one plan or on the number of graph elements.

[`DAlternative`](../FormLang/DiagramSolve.form) describes this family without
calling the selector. [`d_candidates_iff` and `d_every_order`](../FormLang/DiagramOptimal.form)
connect enumeration and the all-orders guarantee to that relation. The
comparison is over `DAlternative` **and** `DValid`, not arbitrary ranks,
port choices, routes, label sizes or planar drawings.

If and only if no ranked alternative is valid, use the [constructive reserve](../FormLang/DiagramWitness.form).
It assigns separate cells to nodes and edge occurrences and routes outside the
band. `d_witness_valid` works for every safe graph, including loops and parallel
edges. It gives no flow-direction or compactness guarantee. The reserve is not
another candidate. [`d_chosen_valid` and `d_chosen_best`](../FormLang/DiagramChoice.form)
apply in both cases: on the reserve the comparison has an empty domain, but
the validity proof is substantive. Checker exhaustion is not a reason to use
the reserve.

## 5. Check concrete diagrams

| Input | Compact orders certified | Shared | Crossings | Bends | Length | Canvas sum |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Tiny](../examples/mermaid/tiny.mmd) | not asserted | 0 | 0 | 0 | 16 | 96 |
| [Retry](../examples/mermaid/retry.mmd) | 2 | 0 | 0 | 5 | 188 | 208 |
| [Build](../examples/mermaid/build.mmd) | 12 | 1 | 0 | 11 | 524 | 262 |
| [Labels and loops](../examples/mermaid/labels.mmd) | not asserted | 0 | 0 | 7 | 255 | 160 |

[`d_retry_score` and `d_build_score`](../FormLang/DiagramSamples.form) prove
successful reading, a **ranked** winner, the order count, measured vector and
checked output for the two literal inputs. In that same module,
`d_retry_search` and `d_build_search` give 3 and 13 proposals respectively,
including the extra outside-track plan. For every reading of Build, the
winner attains one shared run and **every admissible ranked alternative has
at least one**. This follows from the first score coordinate and optimality,
without any assumption about outward normals.

The [external regression](../scripts/test-diagram-svg.py) matches the literals
to both files and independently measures all four SVGs. Tiny and Labels here
are measurements, not additional closed score theorems.

In [Build](../examples/mermaid/build.svg), the two exits from *All pass?*
share the segment `(66,96)` to `(66,98)`: one event, two grid units.
A separate [local port bound](../FormLang/DiagramPorts.form) says that `n`
wire occurrences using outward-normal legs at four cardinal ports force at least
`max(0, n - 4)` overlap events. Orient arrivals outward for this local test.
The separate five-leg witness attains one event. This does not prove that
all `DValid` drawings of Build require an overlap, or minimize shared length.

See [reproduction and proof scope](MERMAID.md#reproduce-the-renderer-checks).
A minimum in this layout family is not a runtime minimum, an assessment of
another renderer or a release certificate.
