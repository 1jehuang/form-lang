# What makes a good flowchart?

This is the contract for a Form renderer. It is **not** a claim that a single
metric captures taste, that every Mermaid program has a drawing in the search
space, or that a drawing is optimal just because it fits on the screen.

## 1. Preserve the message

The input is a flowchart program, not a screenshot. Resolve references by ID,
not by visible text. Keep distinct nodes with identical labels, declarations
without incident edges, parallel arrows, edge captions, direction, cycles and
loops. Unsupported syntax must not silently discard information. Text is data,
not markup. A result is a static SVG, with no scripts, HTML or network fetches.

## 2. Make invalid drawings ineligible

Use the [typed graph](../FormLang/DiagramData.form) and [integer geometry](../FormLang/DiagramGeometry.form).
One unit is four CSS pixels. Positions are centers and sizes are half-extents.
Node boxes and caption boxes include room for the text. A plan assigns one box
per node and one ordered path per edge, in graph order. Require:

- Positive drawing dimensions, enough space for every label, everything in
  bounds and distinct text-bearing boxes separated, including edge captions.
- A route starts on its own source and ends on its own target. Every leg is
  horizontal or vertical and nonzero. No leg enters a node interior, even
  its own. A caption belongs on its own route, not on some other arrow.
- Test geometry in the final orientation, not on a convenient intermediate
  drawing. If nothing is admissible, fail instead of dropping a condition.

These are geometric envelopes and centerlines. Fonts, antialiasing and viewer
behavior are not mathematical rectangles.

## 3. Rank only eligible drawings

Minimize a **lexicographic** vector. First avoid coincident runs of distinct
arrows that make two relationships look like one. Then avoid crossings, then
bends, then total Manhattan wire length, then the sum of the canvas dimensions.
A smaller final coordinate can never pay for a worse earlier one. Prefer the
first proposal on an exact tie for reproducibility. In particular, a compact
diagram with an obscured label is never preferable to a larger valid diagram.

## 4. State the alternatives

A layered layout fixes the ranks, permits changes in the order of nodes
within a rank, and assigns routes under an explicit grid and routing policy.
For exact search, compare with **every** ordering of **each** layer, not just
the one produced by a sorting heuristic. Fixing ranks and routing defines a
restricted family. A comparison over a smaller neighborhood for larger graphs
must say so. Neither claim implies optimality over arbitrary planar drawings,
other label sizes, other routing policies, or other diagram languages.

## 5. What would count as evidence?

Prove the relationship between text, graph, selected drawing and emitted SVG
in Form. Quantify over alternatives independently of which one wins. Prove
that the minimum is feasible and that no valid alternative scores better.
Use actual diagram files, changed inputs, negative cases, and a second reader
of the SVG geometry as checks on the *model*. A nice screenshot cannot replace
a proof. A minimum for diagram quality is not a minimum for CPU runtime or
a release certificate for an executable.
