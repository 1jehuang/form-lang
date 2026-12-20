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
2. [`DPicture`](../FormLang/DiagramRender.form) requires the selected plan,
   its geometric validity and its comparison with every admissible ranked
   alternative. The [layout contract](DIAGRAM-LAYOUT.md) defines the search,
   score, tie break and constructive reserve. A valid reading always has a
   result in the model (`d_read_success`). Returning `none` is equivalent to
   there being no such reading (`d_reject_iff`).
3. [`DSvg`](../FormLang/DiagramSvg.form) specifies the ordered edge, caption
   and node layers, decimal coordinates and escaped character data. The
   exact document spelling is fixed. [Label and byte proofs](../FormLang/DiagramBytes.form)
   relate escaped text to the original graph labels. Every emitted byte is
   at most 126. The grammar uses static SVG, not scripts or HTML.

The command checks `filter_sound` from `DiagramRender.form`. It then checks
literal equality **and** the specification for the proposed buffer in a fresh
kernel invocation before writing it. `DiagramVerified.form` strengthens the
same contract without being rechecked on each render. The proofs concern the
Form functions and byte lists. They do not verify the host, compiler, kernel
implementation, OS I/O, font metrics, pixel appearance or a viewer. Mermaid
has no approved Form release specification.

### Reproduce the renderer checks

```sh
./form --check FormLang/DiagramVerified.form
./form --check FormLang/DiagramSamples.form
./form --check FormLang/DiagramPorts.form
./form --check FormLang/DiagramCheckTests.form
./form --check FormLang/DiagramRankTest.form
python3 -B scripts/test-diagram-svg.py
python3 -B scripts/test-form-filter.py
```

The [sample proofs](../FormLang/DiagramSamples.form) compute the full ranked
search for the two illustrated files. They also prove the exact proposal
counts and minimum number of shared runs in each search. They are clients,
not renderer imports. The external regression compares the input constants
and fresh SVGs byte for byte with the corresponding files. It independently
reads XML, labels, endpoints, geometry and scores. It also tries damaged
results and rejected programs.
The generic filter tests include a deliberately changed proposed byte. These
tests complement the proofs and are not part of the renderer.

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
