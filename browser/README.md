# Form Browser

This is an experimental browser with its own Form document engine. It is
not a WebView. **Use public examples and disposable local test data only.**
It is not ready for accounts or untrusted daily browsing.

## Try it

On x86-64 Linux, start in the repository root with the checkout's `./form`,
Python 3, a C11 compiler, `pkg-config` and Liberation Sans and Mono fonts.
`pkg-config --exists sdl2 wayland-client freetype2 libjpeg libwebp libcurl`
checks the development packages. No display is needed for inspection.

```sh
./browser/run                         # build and open Start
./browser/run path/to/index.html       # restrict local files to this directory tree
python3 -B browser/build.py            # build once for repeated commands
b=browser/out/form-browser
"$b" --size 640x480 --snapshot start.png
"$b" --action tab --action enter --dump
printf 'open:workshop.html\nobserve\nquit\n' | "$b" --agent
"$b" --action open:workshop.html --action tab --action tab \
     --action replace:Robin --action tab --action enter --snapshot robin.png
"$b" --help
```

The last snapshot shows **Robin: 1**. `--action` uses the same renderer and
navigation path as the window. `--dump` emits JSON with the virtual or HTTPS
URL, status, DOM, style values, document-space boxes, drawing operations and
selected text. Pointer coordinates are viewport pixels. Use `--action
resize:320x640` to reflow the current DOM. For a selection, pass `--action
select:X,Y --action extend:X,Y` or `--action select-all`. This exposes the
text in JSON without accessing the system clipboard.

To read a long line or a horizontal gallery, point at it and use the
horizontal wheel or **Shift+wheel**. The CLI equivalents are `--action
pan-right:X,Y` and `--action pan-left:X,Y`. Each moves up to 64 CSS pixels
inside the scrollable area at that viewport point. In a dump, `pan` is
the current offset and `reach` the maximum. Node boxes describe layout
before horizontal panning, while the draw rectangles include clipping.

On Start, open **Make a sighting card**. Type a sample bird, select a
habitat and click the label **Seen in flight**. **Preview** updates the note
in place. **Make card** submits a local GET form to a new document. Choose
**Show query** to compare its encoded address with the text on the card.
Try the same submission without a window:

```sh
browser/out/form-browser --action open:sighting.html --action tab --action tab \
    --action 'replace:Red Kite' --action enter --dump
```

This uses the default Garden radio option. The resulting URL is
`/card.html?bird=Red+Kite&habitat=Garden`. The page reads only the query,
not the host file path. Navigating back reloads the original form defaults.

On the [Form Niri desktop](../docs/NIRI-DESKTOP.md), **Alt+W** launches
`/usr/bin/form-browser`. Press Tab and Enter to follow the guide link, then
Ctrl+[ to return. **Alt+B** still launches the separate [Qt reference
viewer](../docs/FORM-BROWSER.md). The guest is offline.

| Window keys | Action |
| --- | --- |
| Ctrl+L, Enter | Enter an address, then navigate |
| Ctrl+T, Ctrl+W, Ctrl+Tab, Ctrl+1..8 | Open, close, cycle or select tabs |
| Ctrl+click or middle click | Open a link in a new tab |
| Drag, Ctrl+A, Ctrl+C | Select part or all of a page and copy text |
| Ctrl+A then Ctrl+X, Ctrl+V | Cut the selected field value, paste in a field |
| Tab, Shift+Tab, Enter | Focus the next or previous control, activate it |
| Space | Toggle a focused checkbox, select a radio option or press a button |
| Ctrl+[, Ctrl+], Ctrl+R, Esc | Back, Forward, Reload, Stop |
| Ctrl+F, F3, Shift+F3 | Find a phrase and step forward or backward through matches |
| Ctrl+D, Ctrl+B | Toggle a bookmark, show session bookmarks |
| Ctrl+Shift+J | Open a separate Jcode Vault review, if installed |
| Ctrl++, Ctrl+-, Ctrl+0 | Zoom in, zoom out, reset |
| Page Up/Down, Home, End | Scroll the document |
| Horizontal wheel, Shift+wheel | Pan the scrollable row under the pointer |

### Private form handoff (optional, Linux desktop)

Install the companion from `tools/form-vault` in the Jcode checkout, then
restart Form. On a **public** HTTPS form press **Ctrl+Shift+J**, or open the
bookmarks menu with **Ctrl+B** and choose **Review in Jcode Vault**. Check
the proposed address in Vault before loading it. Avoid personalized links,
including paths with identifiers. Local pages and addresses containing a
query or fragment open the Vault home screen instead.

Only the committed address can be proposed, never edits, field values,
cookies or a screenshot. The shortcut starts `~/.local/bin/jcode-vault`
directly, not via the shell or a page link. The companion checks the form
again in its own private window. Choose and approve fields there, not in
the public tab. The shortcut neither fills nor submits anything. The
headless and mobile protocols cannot trigger it or see the review.

## Persistent headless tab

`browser/out/form-browser --agent` (alias `--headless`) keeps a live tab on
stdin/stdout. It returns JSON with rendered text, labeled controls and their
current values. Use `fill REF TEXT`, `focus REF` and `click REF` with references
from the current revision. No viewport is painted until `screenshot` asks for
a PNG of the **same** state. Unlike `--dump`, this is a bounded, paged view,
not a DOM export. See [the agent protocol and runnable example](AGENT.md).

For a **public** form, `browser/out/form-browser --form-plan URL` prints only
standardized field hints, without a normal page dump. A live tab also accepts
`form-plan`. See [the private handoff boundary](AGENT.md#suggesting-private-form-work).
This is discovery only. Do not enter private data in the public tab.

## Jcode Mobile

`browser/out/form-browser --mobile` drives **one** live laptop tab on
inherited stdin/stdout. No desktop capture, display, network listener,
clipboard or path argument is involved. Run the laptop helper from the
matching Jcode Mobile checkout (`python3 -IB scripts/form_browser.py`). Its
account bridge, not this binary, must authenticate access. The Cloud machine
and processes running as that account are trusted. Use only public pages and
disposable example data. This is not a private or authenticated browser.

For an independent semantic tab through that same account connection, send
`agent:390x660` as the **first** line and then use the [agent protocol](AGENT.md).
This never takes over a phone view and does not add a network endpoint.

For the phone viewer, the first UTF-8 line is `start:390x660` optionally followed by a space and
an absolute HTTPS address. Without one it loads the bundled Start page.
Only shipped files in `pages/` are accessible. Only those local examples
can run scripts. Subsequent lines consist of the displayed absolute scroll
offset, one space and one of `scroll`, `click:X,Y`, `resize:WxH`,
`open:https://…`, `back`, `forward`, `reload`, `find:TEXT`, `find-next`,
`find-prev` or (in a focused field) `replace:TEXT` or `enter`. Use LF,
no embedded control bytes. Wait for a complete reply before the next event.
Malformed commands end the session, as do EOF and five idle minutes.
A failed visit returns a status without discarding the previous tab.
The phone viewer's `scroll` offset is vertical. The horizontal pan commands
belong to the CLI and JSON agent protocol, not this viewer event list.

Each reply is `FMB1`, then 11 big-endian unsigned 32-bit words: flags
(1 back, 2 forward, 4 editing, 8 failed), viewport width and height,
scroll, document height, first raster row, row count and four byte lengths
for URL, title, status and PNG. These four payloads follow in order, without
terminators. The phone viewport spans 160–1024 by 96–1280 CSS pixels. The
RGBA PNG includes up to one extra viewport above and below the current one
so the phone can scroll locally. Every row is painted by Form at the original
viewport size. A tap supplies the currently visible offset, not the last
requested one. `python3 -B -m unittest browser.test_mobile` compares crops
with the ordinary CLI and exercises input, refusal, history and resize.
The C adapter and transport are tested, not covered by the renderer proofs.

## What runs where

* **Form:** `Document` owns the renderer arenas, validates commands and
  schedules resources and local programs. `Pipeline` owns cascade rollback,
  retained ranges and the layout retry limit. `Interaction` applies input
  once, and `Display` prepares metadata, overlays and the final pixel span.
  Deferred tabs only request a surface on explicit capture.
  `Html` and `Core` construct the bounded DOM. `Defaults`, `Css`,
  `Media`, `Layer`, `Vars` and `Style` cascade inline styles and eligible
  stylesheets in document order. Pages using `:hover` or `:focus` update
  their cascade on pointer or focus changes. `Layout`, `Lines`, `Tables`
  and `Flex` produce a retained display list. `Overflow` computes scroll
  ranges and clips retained draws.
  `Paint` and `Raster` rasterize boxes, glyph masks and images
  into packed XRGB. `Actions` handles focus, hit testing and edits. `Find`
  searches through styled and wrapped text within a block, folds ASCII case
  and counts non-overlapping matches. Find queries are limited to 128 UTF-8 bytes.
  Use `--action 'find:form browser'`, `--action find-next` or `--action find-prev`.
  `Expression`, `Bindings` and `Script` implement a small local-only JavaScript
  subset with variables, arithmetic, strings, DOM changes and click handlers.
  `Selection` snaps endpoints to UTF-8 scalars, highlights clipped runs and
  copies up to 65,535 bytes of document text, excluding control labels and
  field values. Reflow resets the selection. Only the UI can write to the
  clipboard in response to user input. `Choices` maintains radio groups and
  checkbox state. `Submit` serializes GET forms. `Query` and `Percent` decode
  local result parameters. `Url` and `History`
  resolve addresses and manage 64 entries per tab. `PngOut` encodes opaque
  screenshots and Mobile strips. `Inflate`, `PngPass`, `PngColor` and `PngIn`
  decode static PNGs, including indexed color, transparency keys, Adam7 and
  16-bit samples. The display transfer approximates gamma 2.2 with a fixed-point
  lookup table. There is no ICC profile engine or animation playback.
* **C host:** window controls and input routing, jobs, navigation commits,
  resource access, renderer process management, IPC and inspection. The
  blocking service pump in `render.c` allocates surfaces and services the
  resource and glyph requests made by Form. SDL handles window
  events. On Wayland, `presenter.c` submits shared-memory buffers and waits
  for release before reuse. The renderer uses FreeType for local font metrics,
  glyph masks and static path icons, and libjpeg/libwebp for those bitmap
  formats. The host uses libcurl for HTTPS. An indirect dependency such as
  FreeType can itself still load libpng. None of these libraries
  implements the DOM, page layout or scripting.
* **Boundaries:** each new document gets a fresh renderer process. It loads
  fixed fonts, restricts syscalls, then receives bytes. Requests for CSS and
  images are resolved and checked by the parent. The renderer sends pixels
  and bounded replies, not host pointers. A failed load does not commit a
  new page. Documents are limited to 1 MiB, 16,384 nodes and 65,536 draws.
  A page gets up to 24 requests and 8 MiB of response data, including
  redirect bodies. The guest can run local fixtures under the guest RAM
  limit when a finite `RLIMIT_AS` is unsupported. Web documents require the
  per-process address-space limit.

Local links start at the initial document's directory, not the host's `/`.
The loader opens path components relative to that directory without following
symlinks. Use a dedicated fixture directory. Local files are limited to HTML,
CSS, PNG, JPEG, static WebP and a small SVG icon subset for image requests
only. The local examples and automated tests run offline.

## Reading public pages

On Linux, an explicit HTTPS start address, an address typed into the window
or `--online` enables public HTTPS. Try a tutorial at two widths:

```sh
b=browser/out/form-browser
"$b" --size 1024x680 https://docs.python.org/3/tutorial/ --snapshot tutorial.png
"$b" --size 360x680 https://docs.python.org/3/tutorial/ --snapshot narrow.png
```

The browser identifies itself as `FormBrowser/experimental`. It displays the
HTML the server sends and never runs web scripts. Use a page's **Jump to
content** link or Ctrl+F to get past long menus. Two status messages explain
why a page may look different:

* **Some styles unavailable** means a linked stylesheet was blocked, missing
  or did not fit the resource budget. The other sheets still apply.
* **Stylesheet limit reached. Using basic layout.** On HTTPS pages only, if
  the cascade hits its processing limit, the browser retries once without
  author stylesheets. It centers the body at up to 48em with 1.5 line spacing.
  Inline styles and HTML `hidden` still apply. The document stays in this
  layout on resize, without fetching the assets again. Content hidden only
  by a discarded stylesheet can become visible. This is not article extraction.

The host requires DNS names, public IPv4 destinations on port 443, certificate
and hostname checks, supported response types and same-origin stylesheets and
images. It follows at most three redirects per resource. Simple same-origin
GET forms support text and search fields, checkboxes, radio groups,
required checks and submit buttons. Click a wrapping label or an explicit
`label for=...` to use its control. Checked values default to `on`.
Enter in a text field omits the button. An explicit button sends its own
name and value too. Query-bearing requests cannot redirect to other origins.
**Search text goes in the URL**, including history and dumps. Use sample
values only. POST, file and password controls and form overrides are not
supported. No cookies, proxy, saved credentials, online scripts, or
authenticated browsing. Do not treat these policies as a complete security review.

## Page features and limits

* **Responsive CSS:** `@media` and stylesheet `media` attributes support
  `screen`, `all`, `only` with a media type, comma alternatives and `and`
  combinations of min/max width or height in pixels and
  `prefers-color-scheme: light`. Disabled, print-only and dark-only sheets
  are skipped. Size-dependent sheets can apply after resize. The light
  scheme selects the first of two supported plain colors in `light-dark()`.
  `vw`, `vh`, `vmin` and `vmax` follow the viewport. Ordinary blocks honor
  content-box and border-box sizing, minimum dimensions, and percentage
  width limits against the containing block. A `ch` max-width uses the
  measured zero glyph. The reader still constrains oversized boxes to the
  available width. A normal-flow percentage height needs a definite parent
  height or the initial containing block.
* **Custom properties:** supported declarations can use inherited,
  case-sensitive `--name` values, `var()` aliases and nested fallbacks.
  Names are unescaped and at most 128 bytes. The substitution buffers hold
  511 bytes of text, with at most 16 levels of expansion. Cycles invalidate
  the affected bindings. Substitution still uses the ordinary property
  parser and charges the stylesheet work budget.
* **Flex and overflow:** up to 32 items per container, including simple
  anonymous text items. Supported cases include nested rows and columns,
  gaps, centered wrapped rows and a single shrinkable scroll area next to
  fixed peers. A nonshrinking row can pan inside `overflow-x:auto` or
  `scroll`. `hidden` and `clip` cut off horizontal overflow. Unsupported
  arrangements can fall back to ordinary flow. A flex basis can use
  `min(75%, 220px)` in either order (whole percentages). Height and
  minimum height accept `clamp(50px, 20vw, 110px)` with pixel or viewport
  lengths. These are specific cases, not a general CSS expression parser.
* **Text:** fractional monospace sizes and supported negative letter spacing
  use the local fixed face's design advance. ASCII cell positions follow
  rounded cumulative edges, including across line breaks within a text
  node. Glyph masks still use integer sizes. Multibyte characters use the
  platform glyph advance. No web fonts are fetched.
* **Images:** `object-fit:contain` centers an aspect-preserving bitmap in
  its box. Animated WebP is unsupported. External SVG icons must fit in
  8 KiB and have an integer `viewBox="0 0 W H"` up to 128 by 128, an
  optional plain title and one self-closing filled path. The parser accepts
  lines, cubic curves and limited circular arcs, not inline SVG, transforms,
  references, styles or scripts. Unsupported images use the normal fallback.
* **Navigation:** simple lists in navigation landmarks wrap into rows by
  default. On HTTPS pages, `Menus` recognizes up to 64 explicit button/panel
  pairs inside `nav` or `role=navigation`. Click or focus and press Enter to
  toggle a `button` with `type=button`, `aria-expanded=true` or `false`, and
  `aria-controls` naming the unique ID of the immediately following panel.
  Opening a panel does not override `display:none` or run an event handler.
* **Tables and labels:** automatic columns use bounded content measurements
  so short ranks and icons can leave more room for text. Legacy centering
  can center a table without centering its cells' text. Empty buttons can
  use `aria-label`. Missing images use `alt` when supplied, otherwise
  `[image]` or `?` if space is tight.
* **CSS selectors:** attribute presence, `=`, `~=`, `|=`, `^=`, `$=`, `*=` and
  the ASCII case-insensitive `i` flag. Structural tests include `:first-child`,
  `:last-child`, `:only-child`, `:empty`, `:first-of-type`, `:last-of-type`,
  `:only-of-type` and `:not()` around a single supported simple pseudo-class.
  A comma list shares one rule slot and uses the highest specificity among
  matching branches only. A whole `:where(...)` list has zero specificity.
  Top-level `@layer` blocks and ordering statements support up to 63 flat layers,
  with reversed precedence for important declarations. Nested rules,
  dotted layer names and `:where(...)` inside complex selectors are skipped.
  Also supported: `:link`, `:enabled`,
  `:disabled`, and live `:checked`. Disabled state checks the control's own
  attribute. `[checked]` matches the markup even after a control is toggled.
  A selector has at most 32 tests. Attribute literals are at most 128 bytes.
* **Local scripts:** `getElementById` and a simple `querySelector` (one tag,
  `.class` or `#id`), `textContent`, `value`, `checked`, `className`, and one-token
  `classList.add/remove/toggle` statements. Use `onclick` or
  `addEventListener('click', () => { ... })` on buttons and choices. A
  zero-argument function handler can also use `this`. There are 64 registered
  handler slots. Listeners run in order with separate locals and a shared
  per-click work limit. This is not general DOM event propagation.
* **Local GET results:** read `location.search` or use
  `const p = new URLSearchParams(location.search);` and `p.get('bird')` or
  `p.has('flight')`. The first matching value wins. An absent key yields
  `null`, a bare key yields an empty string. `+` decodes to a space and
  incomplete percent escapes stay literal. NUL and malformed UTF-8 bytes
  become replacement characters. The interpreter supports `!`, `&&` and
  `||` for simple fallbacks. It cannot set the address or request a URL.

## Check the implementation

The normal build checks [the rendering contracts](RENDER-PROOFS.md) in Form.
The native output tests separately compare layout boxes, drawing commands
and whole images with small independent models. To repeat the centering
check at **every supported integer width**, run
`python3 -B browser/test_render_model.py --all-widths` after building.

```sh
python3 -B browser/build.py
python3 -B -Werror -m unittest discover -s browser -v
python3 -B -Werror scripts/kernel/test_niri_desktop.py -v
```

The browser tests use Pillow with WebP support. The clipboard and mouse check uses a private
Xvfb and skips if xvfb-run, xauth or xdotool are not installed. The HTTPS
tests require the openssl command. A test-only link fixture supplies a
private CA, fixed host mappings and preconnected Unix socket pairs instead
of public DNS and TCP. It exercises libcurl TLS, hostname checks, redirects,
GET requests and resource loading, not the public IPv4 socket filter.
`test_guest.py` also needs the built Form kernel,
KVM, cpio and bubblewrap. It compares the same Help navigation dump on an
isolated Linux tree and the Form guest, with no Qt libraries in the tree.
For the Linux-only set, use `python3 -B -Werror -m unittest discover -s browser
-p 'test_[!g]*.py' -v` (excludes `test_guest.py`). The last command in the
block exercises the full Niri desktop, including the native browser's
Start → Guide → Back pixels,
the scripted preview, the submitted card and its query disclosure.

The browser uses one `architecture 2` call graph for parsing, cascade,
layout, rasterization, controls, scripts, forms, URLs and history. `profile.pin`
requires both the digest of `Profile.form` and a separate contract key covering
the reviewed laws, static data and plans in **every** module. `build.py` takes
one private snapshot, including the transitive word and RAM libraries,
and uses `--assembly-set --architecture` once. `Display` reports the
required `stableRam` proof on this same `Core`-first graph. The law gives
the exact BGR0 bytes for supported retained solid draws under explicit
snapshot and separation conditions. There are no trusted machine calls or substitute peer bodies in
this graph. Form checks the full inventory before writing assembly. Before
publication, `native.py` independently walks the final loaded bytes from the
same Form sources. Form then checks assembly against the RX bytes and modeled
RAM execution, and checks every raw pixel in six document transactions from
that candidate. See [the claims and assumptions](RENDER-PROOFS.md). These
gates do not prove general CSS conformance or physical platform behavior.
GNU ld must retain the static relocations. Do not strip
the file before readback or replace the normal build with a test link.

`flow.py` is an offline **proposal** tool only. It cannot approve a contract.
Review the source, inventory, effects, flows and laws before changing any pin.
Compare the proposal with the reviewed profile without editing anything:

```sh
python3 -B -m unittest browser.test_flow.FlowTest.test_reviewed_profiles
```

`clippedAddress` in `Raster.form` checks the reflected `brPixel` body against
an independent expression for clipping and four-byte addressing. The host
must provide a valid, nonwrapping pixel span. `test_flow.py` also changes
the stride to eight, generates fresh flow evidence and requires rejection.
`queryHexDigit` in `Percent.form` checks the reflected hexadecimal digit
decoder against three ASCII ranges, assuming unsigned comparison, wrapping
subtraction and ordinary addition. A second fresh-profile mutation excludes
uppercase F and must fail. This law is about a single digit, not the whole
query parser or URL policy.

`mediaBoundary` in `Media.form` checks the reflected `cmWithin` comparison
for inclusive minimum and maximum thresholds in hundredths of a pixel. It
assumes unsigned comparisons and a viewport dimension small enough to multiply
by 100 without overflow. Making the minimum exclusive must fail even with a
fresh profile. This checks the comparison, not the entire media parser.

This does **not** prove general memory safety, standards compatibility, the
C adapter, libraries or OS isolation. Pixel and guest comparisons are tests.

## Compatibility limits

The parser, selectors, cascade, line breaking and tables are subsets. Flex
does not implement arbitrary shrinking or wrapped columns. There is no
general grid or positioning implementation, complex text shaping,
full JavaScript, general web API surface, media playback,
persistent site storage or production security assessment. The notebook's
state lasts until reload or navigation. One public page rendering correctly
is not a claim of compatibility with the wider web.
