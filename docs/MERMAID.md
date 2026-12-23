# Checked Mermaid flowcharts

## Render a flowchart to SVG

From the root of the full checkout on Linux x86-64:

```sh
./form --filter FormLang/DiagramRender.form examples/mermaid/retry.mmd > retry.svg
./form --filter FormLang/DiagramRender.form examples/mermaid/build.mmd > build.svg
```

These commands read plain `.mmd` files, not Markdown fences or JSON. The
reader, layout, router, SVG writer and proofs are all Form. No browser,
JavaScript, Python, MMDR or external layout service runs in this path.
The [Retry](../examples/mermaid/retry.svg) and [Build](../examples/mermaid/build.svg)
figures are the actual output bytes. For a minimal input try `graph TD; A-->B`.

| Example | SVG bytes | Grid | Ranked proposals | Bends | Wire length |
| --- | ---: | --- | ---: | ---: | ---: |
| [Retry](../examples/mermaid/retry.mmd) | 2,586 | 124 × 44 | 3 | 3 | 99 |
| [Build](../examples/mermaid/build.mmd) | 4,012 | 71 × 163 | 13 | 4 | 334 |

![Build with three parallel checks, a fix loop and a ship branch](../examples/mermaid/build.svg)

Use a new output name: shell redirection can truncate a file **before** the
checker starts. Only use the result on exit status zero. An unreadable diagram
reports `filter rejected input` on stderr with no SVG. The
[host](FORM-HOST.md#checked-byte-filters) also limits input to 16,384 bytes
and output to 65,536 bytes. Even a smaller valid graph may exhaust proof
resources. That is neither a parse rejection nor a counterexample to a proof.

### Supported flowchart language

The [byte transitions](../FormLang/DiagramRead.form) define a small ASCII
language, not a promise to accept or interpret every Mermaid feature.

- Start with `flowchart` or `graph`, a space or tab, then `TB`, `TD` (alias
  for `TB`), `BT`, `LR` or `RL`. Separate statements with newlines or `;`.
  LF and CRLF work. A last newline is optional. `%%` introduces a line
  comment between statements. At least one node is required.
- IDs use ASCII letters, digits and `_`, with single internal hyphens. A bare
  ID creates a box with that text. `A[Box]`, `B(Round)`, `C{Decision}`,
  `D([Pill])` and `E((Circle))` set the shape and label. First use fixes the
  node index. A later explicit label and shape replace the earlier ones.
  Two IDs with identical labels stay distinct.
- Chain nodes with `-->`, `---`, `-.->`, `==>` or `<-->`. Write a caption
  as `A -->|yes| B` or `A -- yes --> B`. Leave space before a lowercase `o`
  or `x` ID after `---` to avoid unsupported circle/cross connectors. Parallel
  edges, loops, cycles and isolated nodes are retained.
- Titles are nonblank, single-line printable ASCII. Double quotes delimit
  literal punctuation, for example `A["x < y & z"]`. No quote escapes or
  markup interpretation. Use quotes for brackets inside titles. An unfinished
  statement rejects the document, not just the last edge. Directives such as
  `%%{...}`, subgraphs, interactive actions, styling commands, Unicode labels
  and other diagram types are outside this language.

### What the renderer proves

For every source and proposed byte list, [`d_checked_iff`](../FormLang/DiagramVerified.form)
states:

```text
filterMain src = some bs  iff  DCheckedOutput src bs
```

1. [`DReads`](../FormLang/DiagramParse.form) requires a transition for each
   byte, a complete final state and a [safe graph](../FormLang/DiagramReadSafe.form)
   with printable text and in-range endpoints. The trace and parser share the
   single-byte rules. This is not a proof against another parser.
2. [`DPicture`](../FormLang/DiagramPicture.form) requires the selected plan,
   geometric validity, eight additional readability guards and comparison
   with every legible ranked alternative. The [layout contract](DIAGRAM-LAYOUT.md)
   defines the nine costs, tie break and constructive reserve. A valid reading
   always has a result in the model (`d_read_success`). Returning `none` is
   equivalent to there being no such reading (`d_reject_iff`).
3. [`DSvg`](../FormLang/DiagramSvg.form) specifies the ordered edge, caption
   and node layers, decimal coordinates and escaped character data. The
   exact document spelling is fixed. [Label and byte proofs](../FormLang/DiagramBytes.form)
   relate escaped text to the original graph labels. Every emitted byte is
   at most 126. The grammar uses static SVG, not scripts or HTML.

The command checks [`filter_sound`](../FormLang/DiagramRender.form) for
all inputs, including the case where no ranked plan is legible. It then
checks literal equality **and** the specification for the proposed buffer
in a fresh kernel invocation before writing it. The [stronger byte and label
contract](../FormLang/DiagramChecked.form) and the sample proofs are separate
clients, not additional work on every render.

For the exact Tiny, Retry and Build inputs and the three-box chain in four
orientations, Form proves that **no legible drawing has a better objective**.
The proofs link the input, selected plan and output, not just a hand-drawn
example with a good score. This is not a universal guarantee. Even trying
every within-rank order can [miss a better plan](DIAGRAM-LAYOUT.md#when-ranked-is-not-global).
The [selector's minimax theorem](../FormLang/DiagramMinimax.form) prices
eligibility probes and price comparisons, not native execution time.

The proofs concern Form functions and byte lists. They do not verify the
host, compiler, kernel implementation, OS I/O, font metrics, pixel appearance
or a viewer. **Mermaid has no approved Form release specification.**

### What the performance proofs count

The [chat example](../examples/mermaid/chat.mmd) has 14 nodes, 17 edges
and a cycle. Direct normalization of this input with the standalone host
can exceed its checker budget. Instead,
[DiagramChatSample](../FormLang/DiagramChatSample.form) checks closed
intermediate equalities and composes them into `d_chat_filter` and
`d_chat_checked`. The same `filterMain` maps all 505 bytes to the exact
[7,890-byte SVG](../examples/mermaid/chat.svg). The gate independently
quotes both files as lists of naturals. The witnesses are not imported by
the renderer. The 13 proposals lead to seven eligibility tests and six
price comparisons. The seventh proposal wins, including against later
ties. This is a ranked result, not a global drawing optimum.

- [Equivalence](../FormLang/DiagramEquivalence.form) proves that early
  stem rejection and fused wire scoring preserve selection on **any**
  proposal stream, including ties, and preserve the filter result. The
  [grid identities](../FormLang/DiagramOffset.form) justify skipping
  expensive pitch products with a zero multiplier.
- [Pair work](../FormLang/DiagramPairWork.form) counts one event for each
  pair of legs on different wire occurrences, shared across crossing,
  overlap and length calculations. If each event is an independently
  queryable, unknown contribution to a sum, a sufficient transcript must
  query every event. This does not rule out geometric shortcuts that exploit
  correlations between legs.
- [Extraction](../FormLang/DiagramExtraction.form) checks unconditional
  replacements for range construction, membership, [first-match node
  lookup](../FormLang/DiagramIntern.form), grid construction, lane occupancy
  and decimal output.
  The [decimal loop](../FormLang/DiagramDecimalFast.form) writes one digit
  per required byte, including the single zero. These counts are not
  evaluator steps, wall-clock bounds or a proof of the native compiler.
- [Grid construction](../FormLang/DiagramPitch.form) skips pitch calculation
  for empty and single-node rows. The pitch field itself can differ. `dex_grid`
  proves the **complete grid** is unchanged because spread, reach and seat
  placement agree. [Lane occupancy](../FormLang/DiagramBusy.form) walks
  edges and lanes together instead of building indices and looking up both
  lists repeatedly. `dex_busy` also covers unequal lengths: missing lanes
  are never outside lanes and extra lanes have no corresponding edge.
- [Dense lists](../FormLang/DiagramDense.form) proves a conditional lookup
  rule, not a seventh unconditional replacement. For a represented list in
  a pool, an unbroken run and an in-bounds offset, `dd_get` shows that
  subtracting the offset from the head ID gives a valid slot holding the
  same result as `getO`. This does not verify native flag packing or memory
  access. A gap requires following the stored links instead.

### Reproduce the renderer checks

Run the [diagram gate](../scripts/check-diagram.py) from a full checkout:

```sh
python3 -B scripts/check-diagram.py
```

It checks the pinned host digest, requires named Form verdicts with no
reported axiom dependencies and runs both regression suites. The Form
commands use an empty `PATH`. To inspect individual results instead:

```sh
./form --check FormLang/DiagramVerified.form
./form --check FormLang/DiagramExtraction.form
./form --check FormLang/DiagramChatSample.form
./form --check FormLang/DiagramGlobalSamples.form
./form --check FormLang/DiagramRetrySample.form
./form --check FormLang/DiagramBuildSample.form
./form --check FormLang/DiagramBuildCompare.form
./form --check FormLang/DiagramShortcutTests.form
./form --check FormLang/DiagramMinimax.form
python3 -B scripts/test-diagram-svg.py
python3 -B scripts/test-diagram-mutations.py
```

The [SVG regression](../scripts/test-diagram-svg.py) checks input literals,
renders fresh files and compares Retry and Build byte for byte with the
illustrations. It independently reads the XML and measures endpoints,
clearances, labels and all nine costs. It tests damaged drawings, rejected
programs, parallel lanes, ambiguous junctions and banks in different
orientations. The **4,096-byte ceiling for each small direct-filter case**
is a regression test only, not a cap on the staged Chat example, a filter
limit, a size optimum or release policy.

The [mutation suite](../scripts/test-diagram-mutations.py) stages isolated
copies of the real imports. Raising the Build wire floor to 335 or the
extent floor to 235 must fail at `dkq_measure`. Delaying the actual split
must fail at `d_build_score`. Broken SVG, pricing and eligibility code must
also fail under `--filter` with no output. A timeout, resource error or
unrelated type error does not count as a successful rejection.

For host and repository checks, use the matching committed bootstrap sources:

```sh
python3 -B scripts/test-form-filter.py
python3 -B scripts/test-form-budget.py
python3 -B scripts/check-lean-frozen.py
```

These tests exercise the host byte limits, a corrupted proposed buffer,
budget exhaustion versus type rejection, closed sample scores and the freeze
on legacy proofs. On checkout `61707ca5` with checker SHA-256 prefix
`ef9e0490`, the [exported frames](FORM-LANGUAGE.md#exporting-a-term-frame)
contained 250,468 term actions for `DiagramRender`,
327,315 for `DiagramRetrySample` and 457,208 for `DiagramBuildSample`, within
the [ordinary 524,288-action cap](FORM-HOST.md#limits-and-trust). These are
source proof frames, not the additional per-input work of `--filter`.

`bash scripts/check-release.sh` passed separately on that checkout. It checks
the [approved registry](RUNTIME-RELEASE.md), not the SVG filter. Passing it
does not admit a new artifact or certify this renderer.

## Generate Mermaid text from JSON

This is a separate, optional step for users starting from a graph rather
than a `.mmd` file. To generate **text**, not SVG, run:

```sh
python3 scripts/mermaid.py examples/mermaid/retry.json
```

This reads the [retry graph](../examples/mermaid/retry.json) and prints
[these bytes](../examples/mermaid/retry.mmd), including the final newline:

```mermaid
flowchart LR
  n0("Start")
  n1{"Ready?"}
  n2["Retry"]
  n3("Done")
  n0 --> n1
  n1 -->|"Yes"| n3
  n1 -->|"No"| n2
  n2 --> n1
```

Generation needs only the checked-in `form`, its library and Python 3's standard
library. Omit the filename or use `-` to read from stdin:

```sh
python3 scripts/mermaid.py <<'JSON'
{
  "nodes": [{"label": "Start"}, {"label": "Done", "shape": "round"}],
  "edges": [{"from": 0, "to": 1}]
}
JSON
```

### JSON input

- `nodes` is a nonempty array. Each node needs a `label`. Its `shape` is `box`
  (default), `round` or `diamond`. The first node is `n0`, the eleventh `n10`.
  Repeated labels do not merge nodes. Isolated nodes are declared too.
- `edges` defaults to `[]`. Each edge has integer `from` and `to` positions,
  starting at zero, and an optional `label`. Both positions must name nodes.
  Order, duplicate edges, self-loops and cycles are preserved.
- `direction` is `TB` (default), `BT`, `LR` or `RL`. JSON `TD` is an alias for `TB`.
- A label is one or more words separated by one ASCII space. Words contain only
  ASCII letters, digits and `!()+,-./=?`. Omit an edge label rather than using
  an empty string. Quotes, newlines, markup and raw Mermaid directives are not
  inputs. Unknown and duplicate fields are errors.

Try changing the second example's `to` to `2`. Form rejects the whole graph.
The command exits nonzero with a diagnostic on stderr and no diagram on stdout.
The adapter bounds JSON and each generated Form module to 128 KiB, accepts
indices from 0 to 4095 to bound unary expansion and allows 60 seconds per Form
invocation. Generated source can be much larger than the JSON. Resource or
checker failure is not evidence that a graph is invalid.

### What the text generator proves

The [direct Form example](../FormLang/MermaidExample.form) constructs the retry
graph without Python. `--eval` displays constructors, not a rendered diagram.

```sh
./form --check FormLang/MermaidProof.form
./form --check FormLang/MermaidExample.form
./form --eval FormLang/MermaidExample.form mdExample
./form --eval FormLang/MermaidExample.form mdExampleDangling
```

For typed inputs and any `MDText` value `bs`, [the theorem
`md_generate_iff`](../FormLang/MermaidProof.form) states, in mathematical notation:

```text
mdGenerate d ns es = some bs
    iff  MDValid ns es  and  mdDocument d ns es = bs
```

[`md_check_iff`](../FormLang/MermaidGraph.form) relates the computed bounds to
successful node lookup, including position zero. The [writer](../FormLang/Mermaid.form)
prepends bytes to a tail. The specification uses concatenation and a separate
description of the header, declarations, arrows and labels. They share the
[typed alphabet](../FormLang/MermaidText.form), graph accessors and ID function.
[`md_read_id` and `md_id_injective`](../FormLang/MermaidId.form) prove that
reading a printed ID recovers its position and distinct positions cannot collide.

The [adapter](../scripts/mermaid.py) translates JSON into Form constructors and
checks the host digest. It takes `--eval` output only as a proposal. It quotes
the decoded bytes as a literal and runs `--check` on a proof of `MDFlowchart`
for **that literal and the same input** before writing stdout. Neither graph
validation nor Mermaid formatting is implemented in Python.

The theorem starts at a typed graph and ends at a list of `MDByte` values.
Using it from the shell also relies on the Form checker, the JSON-to-constructor
mapping and the interpretation of `cNN` as ASCII byte `NN`. It does not verify
the external parser, layout or SVG rendering.

### Reproduce the generator tests

```sh
python3 -B scripts/test-mermaid.py
```

This checks the direct Form and JSON paths against `retry.mmd`, including exact
whitespace. It also checks rejection of altered output, missing evidence and
mutations of decimal carry, endpoint validation and edge emission.

The optional [browser test](../scripts/test-mermaid-reader.mjs) was run with Node
22 and Chromium. Set `CHROMIUM` to the path of an existing browser executable.
Install the test dependencies outside the repository. The test itself runs offline:

```sh
deps=$(mktemp -d)
npm install --prefix "$deps" --ignore-scripts --no-audit --no-fund \
  playwright-core@1.60.0 mermaid11@npm:mermaid@11.12.2 mermaid@13.0.0
node scripts/test-mermaid-reader.mjs "$deps/node_modules" "$CHROMIUM"
```

With both versions, four generated charts
cover all directions, shapes, a decimal carry, repeated labels, an isolated node,
a retry cycle, a loop and parallel edges. The test compares each parsed graph's
direction, ordered IDs, labels, shapes, endpoints, arrow kinds and multiplicity
to its JSON input. It separately checks SVG labels, captions and link geometry.
These are observed compatibility checks, not a proof about Mermaid.
