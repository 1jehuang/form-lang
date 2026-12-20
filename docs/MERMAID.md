# Checked Mermaid flowcharts

From the root of this checkout on Linux x86-64, run:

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

## Input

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

## What Form proves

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

## Reproduce the tests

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
