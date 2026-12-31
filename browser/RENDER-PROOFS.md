# Which rendering claims does Form check?

The [render profile](Profile.form) and [cascade profile](cascade/Profile.form)
contain **71 distinct named laws across 16 modules**. Both check the same
`Core`, linked once after a byte comparison. Form checks each profile before
producing its assembly. A law can constrain a
single calculation, a call boundary or one step of a loop. This is not a
claim that 64 CSS features, every input page or the final executable have
been proved correct.

## Example: a centered block

For a normal block with `width:auto; max-width:320px; margin:0 auto`, a
parent of width `V` at x = 0, no insets, and `V` positive, the integer model is:

```text
w = min(V, 320)
x = floor((V - w) / 2)
right = V - w - x
```

At 511 px this gives a 320 px block with 95 px on its left and 96 px on its
right. The extra pixel goes on the right by Form's rounding policy. The
[CSS width and auto-margin rule](https://www.w3.org/TR/CSS22/visudet.html#blockwidth)
uses equal margins before rounding. Do not apply this example to a table,
an oversized fixed-width box, or a page that did not receive its styles.

**What connects the math to the code?** In [Defaults.form](Defaults.form),
`autoMarginLeft` and `autoMarginRight` check how automatic margins become
zero lengths and flag bits. In [Layout.form](Layout.form), `sizingMode`,
`borderWidth`, `maxWidth` and `fitWidth` describe the width calculation.
`blockPlacement` checks the actual `lyChildBlock` placement step: subtract
both fixed margins, pass the remaining room to the width calculation, and
use zero, half or all of the spare space for the horizontal offset.
`listPlacement`, `blockDispatch`, `openBlock`, `boxGeometry`, `recordGeometry`
and `boxHeight` check the geometry passed between these stages.

**Why at most one pixel?** `gutterBalance` proves by induction that for a
natural distance `d`, `d = 2q` or `d = 2q + 1`, where `q` is the result of
the same [halfSpace](RenderModel.form) operation used by the block, line and
flex models. The proof carries two consecutive cases and advances by two.
It assumes the natural arithmetic equations for doubling and division by
two: doubling starts at zero and increases by two, division starts at zero
for 0 and 1 and increases by one for every two added pixels. It does not
assume the desired remainder bound. This interpretation is for distances
without word overflow.

**What did the actual binary paint?** `test_render_model.py --all-widths`
uses a 48 px tall green block on white at a fixed viewport height of 192 px.
It constructs the expected image from the formula, not from the browser's
boxes. It compares the node, the retained rectangle and every RGB pixel at
widths 160 through 4096 inclusive. This exhausts that **one input family**.
It is a test, not a proof of parsing, assembly, font rendering or every page.

**What if Firefox differs?** In a local check with Firefox 161.0.1 at one
device pixel per CSS pixel, the same fixture produced identical images at
319, 320, 360, 512 and 1024 px. At 321 and 511 px Firefox put the spare
pixel on the left. Both satisfy `abs(left - right) <= 1`. Form additionally
checks its own choice of side. No Firefox install is needed to run the tests.

## Why a centered column could still render incorrectly

A universal `*` rule selecting border-box sizing means that 24 px of padding
on each side is **inside** an 860 px maximum. Applying a content-box model
instead produced a centered 908 px box. Equal gutters could not detect that
mistake. The sizing mode now selects the inset policy before resolving the
maximum and minimum. The width equations include both limits, a floor for
insets and the reader's final fit-to-room step. A separate native test
checks the two edges, inner width, retained draw and every pixel across a
media breakpoint, a width cap, and a resize.

The selector law `siblingFilter` checks one metered step, including the
exact-name comparison used to find a sibling of the same type. It assumes
that the caller passed the right tag. Parser and mixed-sibling tests cover
that connection experimentally. Neither a correct step nor a screenshot
alone verifies a general CSS cascade.

## Further checked rules

| Source | Examples of constraints on the actual code |
| --- | --- |
| `Core`, `Html`, `Lines` | ASCII folding and the same five whitespace bytes in the HTML and line scanners |
| `Css`, `Defaults`, `Style`, `Media`, `Layer` | Normal and reversed layer priority, alignment keywords, inheritance of line height, viewport axes, pixel rounding, inclusive thresholds, equal-rank cascade order and stylesheet budget charging |
| `Layout`, `Tables`, `Flex` | Insets, percentage and maximum widths, nonnegative margin collapse, minimum height policy, column freezing and allocation steps, weighted growth and justification offsets |
| `Lines`, `Raster` | Exact-fit line breaks, whole-scalar cuts, line alignment, run positions and a shared advance for measuring and painting a glyph |
| `Raster`, `Paint` | Framebuffer address, clipped spans and pixel steps, packed integer alpha blend, source sampling, canvas initialization, vertical culling, draw order and solid rectangle dispatch |
| `Actions`, `Selection`, `Find` | Scroll clamping, back-to-front half-open hit tests, visible text, control exclusion and inline search boundaries |

For the exact list, read the `law` lines in `Profile.form`. The equations
are in their modules, not generated by `flow.py`. In particular, `Conforms`
in `RenderModel.form` means every predicate on the model also holds on the
reflected `ArchBody` of the same signature. `renderRefl` proves this only
when Form can reduce both functions to the same expression. A changed
comparison, read, write or continuation argument can therefore fail even
when its source digest and ordinary flow expression have both been updated.

These are equations over arbitrary operation and continuation handlers.
Interpreting them as browser behavior assumes unsigned comparisons,
saturating ordinary subtraction, valid nonwrapping memory spans, nonzero
divisors on the taken paths, and correct inputs from the other stages.
In particular, the text tests take glyph metrics as inputs. A step law does
not imply that an entire loop terminates or its caller meets every precondition.
The checker, lowering to machine code, C adapter and external libraries are
still trust boundaries. Matching a live browser screenshot is not a premise.

## Reproduce and review

Run from the repository root:

```sh
python3 -B browser/build.py
./form --check --architecture "$(cat browser/profile.pin)" browser/Layout.form
python3 -B -Werror browser/test_render_model.py -v
python3 -B -Werror browser/test_render_model.py --all-widths
python3 -B -Werror browser/test_flow.py -v
```

The short native suite also checks resize, one-sided auto margins, scrolled
borders, exact-fit wrapping, all 256 alpha weights, clipped image scaling,
and clicks immediately before and on a shared edge. The rejection tests
change instructions in private source copies, propose new flows without
the approval footer, and require the **specific theorem** to fail before any
assembly is written. A stronger test changes the shared model and all four
centering calculations to divide by three. They agree with one another,
but `gutterBalance` still fails. A separate test removes a law and updates
the byte digest while retaining the approved key. Form must reject the
smaller job.

The production render and cascade stages each require `2:PROFILE_SHA:CONTRACT_KEY` plus the
ordered module list. The first digest covers the complete `Profile.form`,
including its footer. The second binds the mathematical job independently
of the implementation source hashes. The runtime still uses `2:PROFILE_SHA`
and shares byte-identical `Core` assembly. Neither key is generated in the
build. For a new rule, review the equation, the callee and continuation order,
and the counterexample before approving a new key. Follow the
[architecture contract procedure](../docs/FORM-LANGUAGE.md#ordinary-procedure-models)
on a private copy. `flow.py` proposes only the portion **before** the footer.
