# Which rendering claims does Form check?

The [joint profile](Profile.form) checks the renderer and runtime together,
including a single `Core`, before producing assembly. A law can constrain
a single calculation, a call boundary or one step of a loop. A `compose`
claim can require total correctness through the actual dependencies and
all backedges. Separately the publisher checks the private linked image and
six complete document transactions. **These are different claims.** They
do not imply that arbitrary HTML and CSS produce the right pixels.

## From retained records to a painted surface

`PaintGoal ArchTotal_brPaint` is a finite execution claim, not just an
equation for one iteration. Form generates `ArchTotal` from the actual
control flow. For each group of loop cuts it quantifies over every predicate
family closed under the actual steps. A proof must get from entry to a
return, not merely show that an invariant would still hold if a loop ended.

* `NameModel.form` checks the exact-comparison mode of `brCompare` called
  by `brEq`, including both null cases, byte mismatch and termination. The
  separate `brFold` proof checks ASCII upper-case conversion. The supplied
  finite `NameExact` evidence must justify the comparison value from the
  two byte sequences, not merely assert an answer for the callback.
* `CanvasModel.form` follows the node list in order, taking the first
  matching `html` or `body` with an RGB fill, or white on exhaustion. The
  byte evidence is indexed by a live node reachable from the document's
  first node and count. Neither an empty list nor its one-past address
  needs to name a string.
* `FillModel.form` connects `brPixel` to both `brFill` loops. `FillClipped`
  specifies a fold over the geometric intersection in row-major order,
  with addresses computed independently of the implementation's advancing
  pointers. `fillFrame` lifts a single store's frame property to every byte
  outside that intersection. `fillScreen` specializes the proof to clearing
  the entire scrolled viewport.
* `PaintModel.form` checks the actual canvas call, full clear and finite
  traversal. Vertically culled records need no draw assumptions. Each visible
  record must be a positive-width, borderless, square-cornered, opaque box
  without a link or selected choice bit. `SolidModel.form` links `brPaintRun`
  to `brLink`, `brBox`, `bpChoice` and `brFill`. The handlers for unsupported
  calls return `FFalse`, so taking a text, image or decoration path cannot
  establish this theorem. `DrawList` sequences each rectangle's complete
  effect before the next. Both return values require the complete trace.

The interpretation assumes unsigned arithmetic with the listed laws,
strict decrease of a positive count, valid nonwrapping surface addresses,
stable record and string reads disjoint from the writes, correct literal
addresses and the specified store semantics. The type of memory is arbitrary:
it can record the image, the sequence of writes or both. This does not
establish that a parser and layout run build these records from any particular
document. `FBits` supplies independent operations for wrapping subtraction,
bitwise AND, OR, XOR and both shifts. All linked calls share those operations.
The result cannot rely on replacing an unused operation with its first input.

## From opening a document to committing a frame

`Document.form` owns the per-navigation storage and validates the initial
operation before reading page data. `openPolicy` checks the web isolation
flag and distinguishes the optional local query. `localScriptsOnly` keeps
the script scan off the web path. `Pipeline.form` checks the temporary
allocation rollback and the single permitted stylesheet fallback.
`stableGeometry` checks one complete layout attempt, including the five-pass
guard, glyph request count, scroll clamp and retained-range recheck.

`frameCommit` in `Display.form` checks the composition of `rfStable_done`,
`rfPresent`, `rfRaster`, `rfOverlay`, `rfOverlay_find` and `rfPublish`. It
substitutes all six reflected bodies into one equation. The specification
distinguishes failure, deferred state and successful painting. Selection
precedes the find mark. A frame advertises the document's pixel pointer and
exactly `4 * width * height` bytes only after successful painting. The two
overlay endpoints and the byte multiplier are independently mutated in
`test_flow.py`. The test-only entry counters wrap the real arity-tagged
calls, not the removed host-side decisions.

The equation quantifies over the paint, highlight, match, metadata and
memory handlers. It **does not** prove those handlers implement the full
document semantics, nor that every parser or layout loop terminates.
`test_frame.py` exercises the isolated process directly. Its independent
two-color example compares every raw pixel on open, resize and repeated
capture, bypassing PNG encoding. That comparison is empirical.

For the supported solid class, `PublishModel.form` goes further:
`RasterGoal ArchTotal_rfRaster` links the actual `brPaint`, `rfOverlay` and
`rfPublish`. If either selection endpoint is zero and there is no find
match, the two overlay calls are unreachable. After painting, a nonzero
document error returns zero with **no publication writes**. Otherwise
the result is one and the final state is exactly the painted state followed
by a 64-bit store of `Doc.pixels` to `Frame.output` and a 32-bit store of
`4 * width * height` to `Notice.bytes`. This assumes distinct zero and one,
admitted dimensions, and stable, separate frame, reply and surface storage.

`PresentModel.form` begins one step earlier, at `rfStable` after layout.
On commands other than pick, select-all and find, a prior document error
returns zero immediately. For a local, idle document with null title,
message, hover and focus, and a clear status byte, `NoticeModel.form`
links the actual label and editable checks to the metadata writes. A
deferred reply sets kind 7 without needing a surface. An immediate reply
continues through the raster result on that exact state. The byte snapshot
assumption is important: the only status re-read after writing it observes
the same zero, and metadata must not overlap the document or its strings.

## Which color does each coordinate receive?

`stableColors` is a required law on the actual `ArchTotal_rfStable`. For
the ordinary, successful, immediate case above, the return is one and a
single canvas choice works for the whole published surface. The theorem
does not ask for an expected image, a pre-cleared surface, or a caller
continuation that assumes a correct final color.

* `PointModel.form` proves that the two clipped loops reach a queried
  document coordinate `(i, j)` if it lies in the request. Later writes
  preserve it. A miss preserves the original color. The address is
  `pixels + 4 * (i + (j - scroll) * width)`, not a loop pointer.
* `LayerModel.form` describes one point without memory or stores. Start
  with the canvas. Each covering draw replaces the current color with its
  node's fill. Misses keep the current color. The empty suffix returns it.
  Form derives the 24-bit bound from the canvas and solid-box guards.
* `ColorModel.form` carries this rule through the pointer and byte-count
  stores in `PublishSpec.form`. `PixelRule.filtered` includes the actual
  vertical culling condition. If each live positive height satisfies
  `y < y + height`, `GeometricModel.form` proves that no rectangle covering
  a visible point could have been culled. The resulting rule tests only
  `x <= i`, `i - x < width`, `y <= j` and `j - y < height`. It need not form
  `x + width`.
* `UniqueModel.form` proves determinism of the canvas and layer relations.
  Under the same nonwrap condition, `PixelRule.unique` equates the observed
  color with **every** answer independently derived from those records,
  even when the second derivation chooses its own canvas witness.

The observer requires a visible coordinate, disjoint four-byte footprints
for distinct visible pixels, separation from the two publication fields,
and the readback and disjointness laws of individual stores. This is not a
proof of allocation, stable snapshots, or the parser and layout premises.

### What `stableRam` proves about bytes

`stableRam : StableRam` is a second required law on the generated
`ArchTotal_rfStable`. It specializes the same successful, immediate path
as `stableColors`, starting with a byte-valued map `m`. There is no
arithmetic, countdown, single-store, expected-image or final-memory
hypothesis. The statement is in [StableRam.form](StableRam.form).

* `Carrier` uses `ULift` over the fixed points of the actual 64-bit
  `swWord` normalization. Projection is injective. `cwArithmetic` proves
  all the `FillArithmetic` laws for these words, including modular addition
  and multiplication and saturating subtraction. `cwBits` uses the machine
  operations, including a separate wrapping subtraction.
* `Packed` requires a positive pixel base, a representable exclusive end
  `base + 4 * width * height` and a representable `scroll + height`.
  `packedSurface` and `packedLayout` derive the address and disjointness
  laws rather than assuming them. This permits empty dimensions and does
  not itself guarantee that the byte count fits the 32-bit notice field.
* One successful trace supplies the canvas, the state after the seven
  notice writes and painting, and the two publication writes on that state.
  Form proves byte bounds through all those writes. `Retained` requires the
  original eight-byte fields `Frame.reply`, `Doc.pixels`, `Doc.width` and
  `Doc.height` to miss the notice and visible pixel writes. `retainedRead`
  derives their preservation. Thus the committed bytes agree with
  `pxPublished` reading the **painted** RAM, not just the entry snapshot.
* For each visible coordinate whose four bytes miss the two publication
  stores, `ramAddressExact` identifies the address `p` in natural numbers.
  `RamPixel` gives `PixelRule` for the unmasked four-byte load of the final
  map. The load is `65536*r + 256*g + b`, and the bytes at `p` through
  `p+3` are respectively `b, g, r, 0`. The filtered rule is unconditional
  at such points. The unculled rectangle and uniqueness conclusions still
  take `DrawEnds`. `ramTransfer` carries the same answer to any `PxEffect`
  producer at points with all four bytes outside its private writes.

**Read model:** the reflected execution uses `cwSnapshot m` and `cwByte m`
for earlier reads. The four preservation proofs are not a blanket proof
that record, string, frame or document reads agree with live RAM. For
example, a white clear that aliases `Doc.error` would change a live error
reread. The law still needs the stated idle, command, error, name, solid
draw and no-overlay premises. It does not derive them from HTML, prove
the allocation, or execute all the instructions that produce the paint.

### Concrete store laws

`PixelMemory.form` defines the observer laws for both checks. The canvas
scan proves that its ink is either white or a node fill. Each subsequent
solid draw uses a node fill. Together with the RGB guards this is enough
to use `Palette`: no store has to round-trip arbitrary inhabitants of a
lifted representation type.

`PixelRam.form` proves those single-store laws on the machine's `SystemRam`.
`pxBGR0` gives the three base-256 digits of a 24-bit color in little-endian
order and a zero fourth byte. `pxPalette` proves readback. `pxPointFrame`
and `pxWideFrame` preserve a four-byte read across disjoint four- and
eight-byte writes. These are statements about actual byte addresses, not
just distinct starting pointers. The lifted `Av` operations alone do not
satisfy the entire `FillArithmetic` interface. `BoundedRam` and
`BoundedPublish` relate the bounded carrier to these same RAM operations.

## What actually linked?

The publisher keeps static relocation records (`--emit-relocs`) and runs
[native.py](native.py) on the final private PIE **before** replacing any
executable or bundled pages. It reads back the same architecture pin,
checks each source closure and independently parses the executable subset.
The common [instruction reader](../scripts/kernel/linked.py) starts with
no kernel prelude or assumed procedures. It walks every definition in source
order through the end of `.text`, checking the x86-64 bytes, stack slots,
immediates, arithmetic, memory accesses, branch destinations, direct call
displacements and global addresses. Each public entry and its arity-tagged
alias must coincide with that walk. The static call and data relocations
must agree with both the source-derived sites and the relocated bytes.

Section names alone are insufficient. The gate checks the corresponding
load mappings, literal bytes and terminators, page-aligned zero-fill spans,
program entry, non-executable stack, and loader relocation destinations.
The retained platform-to-Form transfers are checked against the real entry
addresses. `test_native.py` changes instructions, displacements, aliases,
literals, permissions and relocation records without executing a changed
image. A failed publication test preserves the prior binary and page tree.

After that readback, [machine_proof.py](machine_proof.py) quotes the actual
assembly operations and operands separately from the contiguous RX bytes.
[Machine.form](Machine.form) requires assembly to reproduce those bytes,
and proves that re-decoding RAM on every step agrees with the corresponding
modeled assembly machine for every finite history. The initial text must be
loaded and protected against writes on the modeled bus, including interrupts
and devices. The 512 procedures (42,033 sites, 174,771 bytes) are checked in
21 contiguous jobs. Each theorem permits arbitrary surrounding `SeImage`
code. A proof cut is not an artificial return. The gate checks the partition
and pins the imported proof closure. It is **not** one theorem about an ELF
entry point executing a document.

The ELF reader, quotation, placement and partition remain trusted. The extra
static relocation table is not a runtime dependency.

## Where do the source and machine semantics meet?

For `rfPublish`, [lowering_proof.py](lowering_proof.py) also takes the
verbatim procedure from that build's checked `Display.form` closure and the
original flow from its sealed profile. A separate architecture root reflects
the procedure again with the same layout declarations. Its machine input is
the same procedure quotation and RX interval as the whole-image check. The
publisher requires both jobs, even when every assembly byte already agrees.

In [Lowering.form](Lowering.form), `publishLowered` starts with the quoted
text loaded at an arbitrary base, an empty call stack and the two arguments
in RDI and RSI. Form checks the resolved sites, proves all 34 machine steps
and compares the result with `ArchBody_rfPublish` interpreted over the same
initial byte memory. The observations are termination, fault status, RAX
and **every byte outside the temporary stack frame**. The two source stores
use the modeled little-endian RAM in order, not an assumed final image.
`publishEffect` instantiates the very same `published` function used by
`stableColors` with modeled word arithmetic and RAM. A third control changes
only the count field in that independent specification and refreshes its
source pin. Form then rejects `blEffect` even though the source and machine
still agree with one another.

`publishPixel` applies this result four times and reassembles a single
`srLoad` in the actual final configuration. The pixel must miss the stack
at **each** byte and be disjoint from the two output fields. Its original
value is arbitrary. The lowering checks include re-pinned controls for a
two-byte store, swapped red and blue, and a shifted final pixel address.

For this isolated entry, `BlInputs` requires word bounds, separated
stack slots, the four input fields clear of those slots and the first output
store clear of them.
`test_lowering_proof.py` changes a field in both assembly and loaded bytes,
then separately changes a return in both source and flow. The first breaks a
machine step and the second breaks endpoint equality. Neither is executed.

### The actual `rfRaster` call

The same build must also prove `publishCalled` and `publishCalledPixel`.
`CallLayout.form` checks the two adjacent procedures as **one** 274-byte,
70-instruction image. The caller starts at byte zero relative to the slice.
Form resolves the five-byte CALL at byte 116 (site 28) to byte 140 (site
36), with return address at byte 121 (site 29). The sole placement bound
is that adding 140 to the base fits a machine word. An RX-only change to
the displacement fails `clCallEncoding`. Changing both the assembly and
RX to skip the first PUSH still satisfies the paired encoding check, but
fails `clLandingOffset`.

`PublishCaller.form` begins **at the CALL**. It runs that instruction and
all 34 callee instructions in `spRun`, including the check that RET reads
the real saved address. `ClReady` constrains the entry bytes, argument and
frame-pointer ranges, push/pop geometry, and separation of inputs, outputs
and stack slots. It does not prescribe the saved IP or callee result.
Form derives the word bounds after the push, and proves that the original
arguments and data, not a modified stack snapshot, determine publication.

At site 29 execution is live and fault-free. The outer continuation stack,
world, RSP, RBP and extension keys above the modeled registers and scratch
flags are preserved. RAX is one. Every byte outside the temporary slots
agrees with `published` on the **pre-CALL** memory. A disjoint pixel is
unchanged across all 35 steps. The register model does not assign hardware
identities to extension keys.

### Entry and the two post-paint paths

The build also requires these segments of the **same** loaded pair:

| Start | Steps | Checked endpoint |
| --- | ---: | --- |
| Site 0, document pointer in RSI | 6 | `rpEntry` reaches the `brPaint` CALL at site 6 with the document in RDI. |
| Site 7, RAX = 0 | 8 | `rzSteps` terminates or `rzResume` resumes the physical caller, returning zero. |
| Site 7, RAX = 1 | 18 | `rasterSuccess` reaches the `rfOverlay` CALL at site 25 with four arguments. |

The first segment establishes both argument homes and the saved RBP under
word bounds and stack separation. The guard spills and reloads the result,
compares it with zero and resolves the actual JE to site 33. The zero path
protects the saved frame and, for a nonempty continuation, the matching
saved link from that spill. The success path derives the document, anchor,
extent and match from the homes and fields in **site-7 RAM**, before any
spills. `RxReady` requires byte-valued RAM and separation from interfering
stack writes. The proofs give byte frames for each segment.

These are not a continuous execution from entry. Loaded execution of
`brPaint` between sites 6 and 7 is still open. The separate overlay job
below covers only the idle case. Post-paint RAX and RAM are inputs here, not
inferred from the source proof. Tests change an argument home, the jump,
a field offset, a spill and the failure immediate in both assembly and RX.
They also invert the guard or change the failed continuation in the proof.

### The loaded idle overlay call

The normal build also quotes the adjacent `rfOverlay`, `rfRaster` and `rfPublish`
bodies together. This 106-site decode retains the negative relative CALL:
ordinal 61 (raster site 25) targets ordinal 0 and pushes the byte address
`b + 246`, not the continuation ordinal 62. `overlayIdle` checks one `spRun`
from that CALL through the callee RET on the same image. Either the anchor
is zero (22 instructions), or the anchor is nonzero and the extent is zero
(26 instructions). Both paths load a zero match start from the live RAM.
The proof requires the initial word bounds, stack room and separation of
that match word from the writes before the read. It derives the physical
link, restored RBP and RSP, RAX zero, preserved extension keys and world,
and the exact seven private word writes. `ofReject` checks the alternate
fault on a bad return address.

The same job checks all 21 original procedures and 29 cuts in the approved
source closure. `osIdle` runs the reflected entry and find cut on the same
arguments and initial RAM, returns zero and leaves the source map unchanged.
Stores, either painting call and unexpected effects cannot satisfy this
handler. The tests change the second guard in source and flow together,
change matching assembly and RX, and substitute a wrong IP or entry RAM.
Neither active selections nor active matches are covered by this claim.

### From the argument homes through the caller's RET

`rasterTail` checks one 41-step `spRun` from site 26 of the same loaded
pair. There is no assumed return from a callee. The two loads, CALL, all
34 instructions of `rfPublish`, spill, reload, LEAVE and RET contribute
`2 + 1 + 34 + 4` steps. `RasterSites` checks the six additional sites.
`RasterSaved` uses separation of the initial saved words from the private
writes and both publication destinations to derive their preservation.
The result spill must also miss each relevant saved word.

The final RAX is one. RBP is the initial saved word at the caller's
frame base and RSP points two words past that base. An empty logical
stack terminates without a fault. With an outer continuation, the initial
physical return address must name its head in the linked IP map. RET checks
the surviving word and resumes at that ordinal with the remaining stack.
Both cases preserve the world and extension keys.

`rtEffect` observes `gdRam` of that final configuration, not a separate
memory witness. Every byte outside the CALL push, callee frame and caller
result spill agrees with `pxPublished` on the site-26 RAM. `rasterDelivered`
applies the shared `PxConsumer` to this effect when the initial words at
RBP-8 and RBP-16 contain the frame and document pointers. The source law
supplies such a consumer for its particular paint state and canvas. The
two checks **do not** show that the machine reached site 26 with that state
or that it established those homes by executing the earlier renderer.

The negative tests change each argument load and the result reload in both
assembly and RX. These are valid encodings but fail the site proofs. Other
controls shorten the pointer separation to four bytes, change the return
ordinal, or try to deliver the entry RAM rather than the final RAM.

All these runs fetch from the initial text image, permit the accesses
and exclude interrupts. Source slicing and quotation are trusted. Neither
the real loader or CPU, the C adapter, general procedure lowering nor file
integrity after checking is established here.

### From the idle overlay CALL through the caller's RET

The fourth replay reuses all three quotations. `otSame` equates the two
copies of the assembled raster and publication bodies **before** address
resolution. The 106-site image alone supplies fetches, targets and return
IPs. `opTailSites` checks the forward CALL at ordinal 64 targets 72 and
`opTailReturn` derives the pushed byte address `b + 138 + 121`. The same
publication and epilogue proofs now take a raster base ordinal, zero for
the original pair and 36 for this triple.

`rasterIdleTail` proves one 63- or 67-instruction history, starting at
raster site 25 with the idle conditions above. The stack, byte and
publication hypotheses are **all at site 25**. The two argument homes
must also miss the publication stack area. `omOutside` proves that this
area already contains every idle overlay write. `omReady` and `omOuter`
transport the input contract and the physical return link through the
actual seven stores. Neither a post-overlay state nor its readiness is
assumed. `omPublished` transports the live width, height, pixels and reply
reads, allowing the public writes to overlap. The resulting `RtPost` and
`otDeliver` give the restored registers, continuation and returned bytes
relative to the **pre-overlay** RAM with the same private-byte exception.
The overlay source job remains separately required. This history still
does not execute `brPaint` or the preceding argument preparation.

### The loaded brPixel call

A required replay checks the adjacent 58-site `brPixel` and 113-site
`brFill` bodies together. `pixelLoaded` starts at local site 64 of
`brFill`, not with preloaded arguments or a supplied function result.
The three MOVs reload the document, x and y from the caller's homes.
The signed CALL at site 67 jumps to ordinal zero and saves byte address
`b + 476` for ordinal 126 (local site 68). All three unsigned branches
and both returns use the lookup table of this same image.

`pvTotal` splits on the original bytes. `PuExec` checks the reflected
source with concrete little-endian reads and unchanged source RAM.
The following counts include the reloads, CALL, prologue and RET:

| First applicable condition | RAX on resuming the caller | Steps |
| --- | --- | ---: |
| x at or beyond width | 0 | 20 |
| y before scroll | 0 | 27 |
| y minus scroll at or beyond height | 0 | 40 |
| Otherwise | packed address with word arithmetic | 59 |

With the exclusive allocation end below the word limit,
`pixelLoadedAddress` proves the last result is the natural address
`pixels + 4 * (x + width * (y - scroll))`. `PnStart` requires byte-valued
RAM, word-sized RBP and RSP, enough stack space, and the four document
fields clear of the private frame. `PdLive` preserves the physical return
link, saved RBP and every byte outside the push and callee slots through
the spills. The machine returns with the caller's RBP, RSP, world and
continuation, not with a copy of the original RAM. Controls change the
CALL, a reload, each guard target, stride, pixel field and zero result
in matching assembly and RX bytes. Other controls reapprove a wrong
source stride or change a saved address, home or returned RAM.

### The loaded rectangle, from the return of brPixel

The same build must pass a separate semantic job. It copies the complete `brPixel` and `brFill` procedures from
`Raster.form`, their approved flows and all five `brFill` cuts. The 113-site,
438-byte `brFill` quotation comes from the original assembly and mapped RX
interval. All jobs share the staged libraries and source seals. Keeping
whole histories in separate roots fits the existing limit on the serialized
proof frame without raising that limit or introducing a cut inside a run.
The joint production architecture still checks the original compositions.

`fillLoadedPaint` starts at site 68. Its input RAX is the nonzero pointer
returned by `brPixel`, **not** a result derived by executing that call here.
For a positive clipped rectangle of width W and height H, one `spRun` takes
exactly `13 + H * (6 + 11 * W + 12) + 3` instructions through RET:

| Sites | Executed instructions |
| --- | --- |
| 68–80 | Save and test RAX, fall through the near JE, multiply the clipped width and surface width by four, and store both. |
| 81–86 | Initialize the cursor and exclusive stop for each row. |
| 87–97 | Store one four-byte pixel, advance the cursor and resolve the signed JB to 87 or fall through to 98. |
| 98–109 | Increment y, add the pitch, compare with bottom and resolve the second JB to 81 or fall through to 110. |
| 110–112 | Set RAX to zero, LEAVE, then RET using the surviving saved frame and physical link. |

The inner and outer inductions are `fmRun` and `ftRun`. Their direct
loaded specializations include `fillLoadedRow` (87 to 98) and
`fillLoadedRectangle` (81 through RET). Neither assumes loop termination,
readback of the next row's inputs or a correct jump destination. Only the
unused final row pointer may wrap. `fillLoadedNull` checks the other outcome:
RAX zero takes the near JE to 110 and returns in eight steps, changing no
RAM outside the row-pointer spill. Both paths cover an empty continuation
and a nonempty one whose initial saved link names its head.

On the source side, `FwSource` checks the paint cut with exactly one call
on the original document and coordinates, supplies the same RAX result,
and checks the zero return at done. `FySource` constructs the least joint
execution of the reflected line and fill cuts. The independent natural
fold `fyGrid` advances by the full pitch, not the clipped width. For
`0 <= i < W` and `0 <= j < H` the returned machine's `gdRam` contains B, G,
R, 0 at `pixels + 4 * ((x + i) + width * (row + j))`, where `row` is relative
to the viewport. Every byte outside the written row spans and six private
homes is unchanged from site 68. This includes padding. The result also
identifies the return register, restored RBP and RSP, world and continuation.

`FvStart` requires the initial unscaled homes, the supplied pointer, a
bounded packed allocation and viewport, clipping inequalities, byte-valued
RAM and physical stack separation. The color must fit RGB. These hypotheses
are **not** a proof of the preceding machine clipping or of `brPaint`.
The tests reapprove incorrect source and flow pairs, change matching
assembly operands and RX bytes, shorten a protected span and substitute
entry RAM for the final pixel observation.

### One loaded history through both returns

The build also requires `fillCalledPaint` and `fillCalledNull`. These do
not concatenate two observations. `pmJoin` splits one `spRun` at the actual
returned configuration. The byte decoder, instruction map and physical
IP map are fixed by the site-64 RAM throughout. `pmSame` identifies the
standalone image with the assembled suffix, including operand fields.
`pmLoaded` resolves all three suffix jumps using the 171-site lookup.
Only the instruction ordinals shift by 58, not the stack or an outer
continuation. `FillStandalone.form` checks all zero-origin corollaries.

* The nonempty path takes **75 + H × (18 + 11 × W)** instructions. The
  initial document fields, clipped homes and geometry imply all three
  successful guards. `pmStart` derives the pointer and every live home at
  site 68. Both `PuExec` and `FwSource` use the same pre-CALL RAM, arguments
  and computed address. `pmDeliver` proves BGR0 at every painted coordinate
  in the returned `gdRam` and pointwise agreement with the original-RAM
  fold outside the private stack writes. Every byte there outside the
  row spans is unchanged, including padding.
* The rejected paths take **28, 35 or 48** instructions. `PmOutside`
  uses only comparisons of the initial inputs. The source returns zero
  with unchanged RAM, and the machine preserves every byte outside the
  private call frame and the row-pointer home. No RGB or allocation bound
  is needed to reject an out-of-viewport coordinate.

`PmStack` relates RSP to the 112-byte caller frame. `pmHome`, `pmRbp` and
`pmIp` separate the caller homes, saved RBP and outer link from the callee.
`pmOuter` transports the link from the original RAM. Neither path assumes
that the callee returned correctly. Starts still require byte-valued RAM,
stack bounds, separated document fields, the initial bottom relation and
a correct saved IP for a nonempty continuation. The paint path also needs
the unscaled count and stride, packed geometry, RGB and separation of the
allocation from the live caller words. These runs start **after clipping**
and do not execute `brPaint`.

To fit the same serialized frame, [proof_slice.py](proof_slice.py) stages
only the needed whole declarations from an already pinned machine library
in a fresh directory. The input and resulting machine libraries have
independent review hashes. All imports, complete live constructor families,
`Machine.form`, both quotations, and every non-library proof stay intact.
The projection supplies no proof receipts. Form rechecks both `BmVerified`
jobs, including `BmRuns`, and the joined theorem with the current source
and flow seal. The full machine, standalone rectangle and pointer gates
remain mandatory. Tests check verbatim retained spans and reject mismatched
quotations, a wrong relocated target, stack overlap, wrong step counts and
observation of the input RAM instead of the returned bytes.

### From brFill procedure entry to the outer RET

The required `EntryFill` replay checks [fillLoadedEntry](ClipFull.form).
It starts at the PUSH, ordinal 58 in the real linked `brPixel` + `brFill`
image. All six arguments come from entry registers. The source interpreter
and instruction decoder start on the **same byte map**. `CjFull` gives three
outcomes. No caller supplies the selected branch, clipped dimensions,
callee result, or the memory at any intermediate instruction.

Write `sat(a,b)` for natural subtraction truncated at zero. The horizontal
count W is `min(w, sat(width,x))`. With positive W, the code computes
`bottom = y + min(h, sat(height + scroll,y))` on the **original** y before
selecting `top = max(y,scroll)`. The two additions in this expression have
word semantics. `crCols` and `crRows` prove the natural bounds needed for
the nonempty path. The reflected subtraction is `natSub`, not `swSub`.
`cuValue` relates it to SUB and the actual conditional move on borrow.

Each minimum takes 10 instructions if the request fits, 12 if it needs
replacement. Let A and B be those counts for width and height. Let T be
8 when y is at least scroll, 10 when y is raised. The following counts
are instruction steps, not cycles. They include the outer return.

| Outcome | Exact steps from entry | Source and returned bytes |
| --- | ---: | --- |
| W = 0 | `19 + A` | Skip the scroll read and all pixel calls. Source RAM unchanged. |
| W > 0, bottom ≤ top | `33 + A + B + T` | Take the final JAE, including equality. Source RAM unchanged. |
| W > 0, H = bottom − top > 0 | `30 + A + B + T + 75 + H × (18 + 11 × W)` | One real `brPixel` call and the complete row-major rectangle. |

`ckLoaded` resolves all five prefix jumps. `cjRoute` executes the prologue,
argument spills, clipping, and both early-return paths. `cjResident` and
`cjSame` prove that decoding after those stores yields the entry image.
`cjPositive` joins the successful case to the site-64 history. The final
`spRun` uses only the entry machine, including its physical IP map.
`cyZero`, `cyShort` and `cyPainted` check the actual reflected entry and
cuts. The last uses `PuExec` and `FwSource` with the same source pointer.

Every path returns zero, restores the incoming RBP, advances entry RSP
by eight in word arithmetic and preserves the world. RET either terminates
or resumes the named continuation. On early exits every byte outside
`CvOutside`'s private stack region is unchanged. On success every painted
coordinate has the requested BGR0 in the **returned** RAM, without a
stack exception on that observation. Outside the two private frame regions
(`CjAway`), the final bytes agree with the source grid on **entry** RAM.
Every such byte outside the row spans is unchanged, including padding.

The theorem assumes byte RAM, word registers, at least 200 bytes below
entry RSP, resident bounded code, RGB, a nonzero packed allocation with
bounded exclusive end, and a bounded viewport sum. It requires the explicit
text, document and stack separations in `CjText`, `CjField`, `FvSpace` and
`FvClear` and the physical return IP for a nonempty chain. Fetch remains
immutable, accesses permitted and interrupts disabled. This does not yet
execute `brPaint` or prove arbitrary live-memory safety.

The original paired job still compares both quotations and checks both
continuations. The entry job uses the linked quotation directly. Its
separate projection pin covers the additional machine lemmas. Compact
conjunctions pass every field to one eliminator, avoiding duplicated
projection terms without dropping premises. Tests reapprove a bypass of
`done`, alter matching instruction operands and RX bytes, and challenge
saturation, equality, restored RBP and final pixel observations.

### Loaded brPaint: arguments and display-list dispatch

Two more mandatory jobs use the same 82 instructions (319 bytes) and
verbatim source slice. This includes 31 procedures, 46 cuts, both canvas
strings in their original declaration order, the actual address operands
in **use** order and the `CssTypes` layout used by `brWatching`. Both jobs
check all 154 body and flow receipts. The full machine batches, earlier
semantic jobs and independent source contracts are still required.

* [paintLoadedArguments](PaintAgreement.form) interprets the actual
  entry with resumable calls. Starting with the entry RAM and registers,
  24 instructions save the caller, read five document fields, compute
  the wrapping viewport bottom and reach the `brCanvas` CALL. The argument
  in RDI is the original document. At site 25, **given** a live return
  with the prescribed RBP, RSP, byte RAM, word-sized RAX and eight
  retained stack words, seven instructions spill the color and reach
  the `brFill` CALL with (document, 0, scroll, width, height, color).
  The five inputs to the loop come from the preloaded snapshot, not
  fresh document reads on a post-call map. Neither CALL runs in this job.
* [paintLoadedDispatch](PaintDispatch.form) starts at site 33 with the
  actual homes after the fill call. It reads the text and the source
  inputs from the same RAM. It proves an exhaustive alternative without
  assuming a branch outcome, a first-hit witness or intermediate states.
  The signed backedge of -141 bytes leads to site 33. The height test
  uses a wrapping sum, both equality edges skip, and each skip advances
  the cursor by 64 in word arithmetic and decrements the count.

Let **j** be the number of skipped records and **h** the number among
those that reach the height test. [tnDuration](PaintClock.form) proves
these counts of machine instructions, not hardware cycles:

| Outcome | Exact steps from site 33 | Observation |
| --- | ---: | --- |
| All skipped, including zero records | `14 + 22j + 11h` | [paintLoadedCulled](PaintDispatch.form) reads, spills and reloads `Doc_error` and executes the selected LEAVE and RET. RAX is 1 exactly for zero error. |
| First visible record | `24 + 22j + 11h` | [paintLoadedVisible](PaintDispatch.form) reaches site 57 **before** the `brPaintRun` CALL. RDI and RSI match the reflected document and cursor. RBP, RSP and the remaining count are live. |

The suffix needs resident bounded text, byte RAM, frame geometry and
separation of the actual reads from five writable homes (cursor, count,
y, extent and error). It needs no height separation on a first-test skip
or record separation past the first hit. Only the return path needs the
error-field separation and matching physical link for a nonempty caller
stack. It restores the saved RBP and caller RSP. Both outcomes preserve
the world and every byte outside the five homes. Fetch is immutable,
accesses permitted and interrupts disabled. The isolation of this text
does not prove execution of an external callee or a continuous path from
the raster caller. Tests change assembly and RX together, reapprove wrong
source and flow pairs, and challenge both durations, the visible cursor
and the observation of RAM after RET.

### The actual canvas CALL inside brPaint

Three additional mandatory replays use the same build. They share the
[branch proof](CanvasPaths.form) between the linked and reflected caller
jobs. This is a proof by composition, not a single oversized source job.

* [CanvasLoaded](CanvasLoaded.form) decodes all 61 sites (244 bytes) of
  `brCanvas`. It checks the reflected entry and loop against 17 instructions
  through the empty-list RET, or 21 to the first `brEq` CALL. The source
  constant equals the signed MOV immediate by [veWhiteBytes](CanvasReflect.form).
  A wrong incoming return word on the white path faults at RET, as
  [vdFault](CanvasWhite.form) proves for the placed sites.
* [paintCalledCanvas](CanvasCalled.form) starts with one contiguous
  ten-procedure image from `brCanvas` through `brPaint`. Its 1,094 sites and
  4,539 bytes include the 951 intervening instructions. [vxView](CanvasView.form)
  identifies the two ends with the independent quotations. Form derives
  the [4,220-byte prefix width](CanvasWidth.form), the [physical return
  address](CanvasReturnIp.form) at base + 4,316, and the signed CALL
  displacement of -4,316. The CALL pushes that address and enters site
  zero in the same decoded image. Neither a returned register file nor a
  preserved caller frame is supplied by the caller.
* [paintCanvasAgreement](CanvasActive.form) checks both actual reflected
  bodies against execution for **every** placement satisfying the two
  site windows. It proves those same [VyPaths](CanvasPaths.form) from
  the windows and also exposes `vyConnect` to consume them directly.
  The linked job establishes the windows and paths on the actual bytes.
  Both source jobs require all 154 body and flow receipts.

| Document at entry | Instructions from paint entry | Last observation |
| --- | ---: | --- |
| Empty node list | 49 = 24 + 1 + 17 + 7 | The white return resumes site 25. The six registers at site 32 match the reflected fill arguments, including the returned `0xffffff`. |
| Positive node count | 46 = 24 + 1 + 21 | Before the first `brEq` CALL, RDI is the original first node's name, RSI the RIP-relative `bpHtml` address, and the saved word still matches the caller's continuation. |

[VrEntry](CanvasCaller.form) requires bounded ABI words, byte RAM, room
for both frames (184 bytes) and separation of the actual document reads
from earlier stores. [VuClear](CanvasReach.form) adds name-read separation
only for a positive count. Source RAM is unchanged at these cuts. Machine
RAM includes the private frame writes. The white path proves survival of
eight caller words and equality to entry RAM outside the affected regions.
The text bounds, immutable fetch, permitted accesses and quiet environment
remain explicit. The proof does **not** execute the comparison or fill CALL,
justify the literal contents, or establish the full nonempty search.

The tests alter matching assembly and RX fields, reapprove incorrect
source/flow pairs, and change an intervening chunk's width, the physical
link and the value passed to the continuation. Large operands are also
checked as four octets before arithmetic. The tests require a specific
type error, never a checker budget refusal.

### The actual Fill CALL inside brPaint

[paintFillAgreement](LiftAgreement.form) starts **before** site 32 of
`brPaint`. [ucResident](LiftResident.form) supplies the site and IP facts
from the RAM-decoded 171-instruction Pixel/Fill pair and 82-instruction
Paint caller, linked across the intervening image. The two jobs share
`UcSites`. It specifies instructions and IP bounds, not a callee result,
a stack history or a memory transformation.

The build checks these intervening intervals separately:

| After | Before | Complete procedures | Instructions | Bytes |
| --- | --- | ---: | ---: | ---: |
| `brFill` | `brPaint` | 83 | 6,967 | [28,382](LiftWidth.form) |
| `brEq` | `brCanvas` | 113 | 8,828 | [35,797](TagWidth.form) |

[The quotation](interval_proof.py) uses the same frames and operand fields
as the independent machine jobs, which remain mandatory. [Form](IntervalProof.form)
checks the assembled text against all RX bytes, positive site lengths
and a balanced sum with checked carries. The first span includes 24,162
bytes before the actual 244-byte Canvas and 3,976 after it. `ugSame`
identifies that section with the standalone Canvas image. No padding or
Python-computed width is assumed. The unvisited code is quoted, not read
from data RAM or executed by the Fill proof.

The [signed displacement](LiftLanding.form) is −28,952 bytes. It lands
at ordinal 58, not byte 58. The CALL pushes Paint entry + 132 and the
nested Pixel CALL pushes Pixel entry + 476. [ucInputs](LiftPush.form)
derives the first link and preserves the four document measurements.
Each duration in the Fill table above **increases by one**. The RET
resumes Paint site 33 in that same machine, with zero in RAX, restored
RBP and RSP, and unchanged world. [udOriginal](LiftOriginal.form) compares
the reflected Fill result and the returned grid to RAM **before** the
push, not to a map containing the new return address. The outside-byte
claim excludes the callee stack regions and the eight pushed bytes.
The painted pixel observations have no such exclusion.

`UcSafe` requires byte RAM, word registers, at least 208 bytes below
caller RSP, a nonzero bounded framebuffer, bounded viewport sum, RGB,
and the stated document, stack and framebuffer separations. Fetch stays
immutable, accesses permitted and interrupts disabled. This result alone
does not justify site 32's arguments from Paint entry or run site 33.
Controls change RX inside each gap, the CALL operand and matching RX,
interval width, resident base, stack aliasing, original source RAM and
instruction count. Budget refusal is not counted as a type error.

### A continuous Paint history through the background Fill

For a document with zero nodes the following three mandatory replays
compose without supplying a register file at either CALL or RET:

1. [paintWhiteResident](LiftLinked.form) decodes Pixel/Fill, Canvas and
   Paint from the same RAM. The two unvisited sections are exactly the
   cuts of the checked Fill interval. The prefix before Canvas ends
   at Pixel entry + 24,819. Positive site widths rule out an earlier
   coincident start. Both backward CALLs from Paint and the nested
   Pixel CALL resolve against **one** dispatch and physical IP map.
2. [paintWhiteStart](LiftBegin.form) executes the first 49 steps,
   including the real Canvas CALL and RET. The returned white word is
   spilled at RBP − 80. [ueFields](LiftFields.form) proves that the four
   geometry and allocation loads survive all these writes. [ueSafe](LiftSafe.form)
   obtains the Fill preconditions for the exact maps at site 32, including
   bounded register words and the RGB bound on the returned constant.
3. [paintFillFrom](LiftFrom.form) takes any [UfStart](LiftStart.form)
   established this way. It applies the complete site-32 theorem and
   transfers each of its three final-state claims by the execution
   concatenation law. At the 49-step cut the final configuration is
   literally the last state of a run from Paint entry of length
   **50 plus the corresponding duration from Fill entry**. It is not a
   separate run from a freshly decoded or postulated state.

The inputs are the resident bounded code, [VrEntry](CanvasCaller.form),
zero node count and [UeSafe](LiftSafe.form) on the original registers
and document. They retain the address, stack and allocation exclusions.
This history ends on return to Paint site 33. This intermediate result
compares against the **site-32** pre-push map. The viewport jobs below
use the prefix frame to recover the stronger entry-RAM guarantee.
Neither the later display loop nor a nonempty Canvas is part of this
composition. Negative tests challenge the Canvas byte address and
ordinal, both the stored and reloaded return word, the RET fetch,
a document field aliased to the color spill and the combined clock.

### Viewport clear against Paint entry RAM

The four viewport jobs strengthen the preceding result. For zero nodes,
the physical history from Paint entry now yields **every cleared pixel,
the preserved caller words and the actual count-reload state**. For a
nonempty Canvas the reflected proof below already covers the full search.
The loaded clear applies after any proved prefix with the required live
arguments. A standalone search and a separate Fill run do not constitute
such a prefix.

* [paintClearSource](ClearHead.form) constructs the search from the two
  resident keys, bounds and record exclusions. It executes the reflected
  calls to Canvas and Fill and reaches a loop cut that checks all six
  arguments: document, draw cursor, remaining count, scroll, word bottom
  and the explicit grid on the original map. [uyWhite](ClearHead.form)
  needs no key premises on the empty list. [uySource](ClearInvoke.form)
  also accepts the same walk with any continuation proved on that grid.
* [paintClearWhite](ClearWhite.form) derives both the 49-step cut and the
  [live arguments](ClearPort.form) from the original inputs above. The
  machine uses x = 0, y = scroll and the original width and height. The
  [clipping proof](ClearSize.form) uses the nonwrapping viewport bottom
  to recover those dimensions and the first row at offset zero.
* [paintClearFrom](ClearFrom.form) runs the CALL, the entire Fill path and
  the checked RET from that cut. [yhTime](ClearResult.form) selects the
  zero-width duration first, the short duration for zero height with
  positive width, and the full painted duration otherwise. Both empty
  cases preserve the source map. No branch choice or post-map is an input.
* [paintClearReturn](ClearReturn.form) combines that result with the live
  facts and separation of the eight Paint homes from the allocation.
  The machine is at site 33 with the same world and caller chain, RAX zero,
  RBP at the Paint frame and RSP restored. [uzCopies](ClearHomes.form)
  preserves each eight-byte word across the CALL slot, Fill and Pixel
  frames and row writes. [yhGridAt](ClearOriginal.form) compares to the
  packed grid **on Paint entry RAM**, not the private map at site 32.

For each x < width and y < height, the bytes at
`pixels + 4 × (x + width × y)` are B, G, R and zero on return. This pixel
statement has **no stack exception**. General byte agreement with the grid
uses [YhGuard](ClearView.form), which excludes the caller and callee stack
writes using only entry RSP. Away from the row spans those bytes equal
original RAM. The allocation base must be nonzero and its exclusive end
and scroll + height must fit. No arbitrary aliasing or execution of a
positive visible draw follows from this result.

The placement replays still require the complete code quotations. Only
the consumers of placement use the concrete packing proofs. Replayed
execution terms use the same site equalities. Controls reapprove changed
source and flow, lose the Canvas map, substitute the pre-clear map, swap
the pitch, misplace homes, alter the duration and RET site, and claim
pixels from the wrong RAM. A checker resource failure is never evidence
for any of these controls.

### First visible brPaintRun in the loaded display loop

The three Draw jobs continue the hit case above. [drawLoadedEntry](DrawLoaded.form)
checks the reflected body against the actual 156-site, 660-byte procedure.
[drawPairResident](DrawResident.form) decodes the contiguous 238-site,
979-byte `brPaintRun` / `brPaint` pair from RAM. In that image the
[backward CALL](DrawLanding.form) displaces by -886 from the physical
return address at base + 886. The placement proof also derives the IP
at base + 107 just after the nested `brLink` CALL site.

[paintCalledDraw](DrawFirst.form) works for every such [placement](DrawWindow.form).
It starts at the site-33 count test, with a nonempty suffix after **j**
culled records and a visible next record. It follows the reflected loop
to the same first hit, executes site 57, pushes the return IP and runs
[the callee](DrawBody.form) in the same machine. Neither the site-57
state nor the callee inputs are hypotheses. With **h** as above:

| Width of first hit | Instructions from site 33 | Last observation |
| --- | ---: | --- |
| Zero | `40 + 22j + 11h` | After 24 dispatch steps plus skips, one CALL and 15 callee steps, RET resumes paint site 58 with RAX zero and the caller's frame restored. |
| Positive | `50 + 22j + 11h` | One CALL and 25 callee steps after dispatch, before the first `brLink` CALL. The hover argument and the node, kind and nested link reads agree with the original RAM. |

[RsEntry and RsMore](DrawMemory.form) require bounded pointers, 112 bytes
of stack headroom, and separation of live reads from earlier loop writes,
the CALL push and the relevant callee stores. Only the positive path needs
the nested reads. The source map stays unchanged while the machine writes
private stack bytes. The proof does not execute `brLink`, paint a positive
run, or advance past the returning draw. Tests alter matched RX and assembly,
reapprove source changes, and check the displacement, CALL duration, return
register, push alias and nested address. [rhDoneField](DrawPlacement.form)
checks the terminal MOV independently so its mutation fails by type.

### Loaded exact name comparison

[nameLoaded](NameLoaded.form) checks the reflected `brEq` and `brCompare`
bodies and their actual 70-site, 273-byte image in one replay. The caller
starts at ordinal 57. Its ninth instruction pushes base + 263 and calls
ordinal zero with fold mode zero. [vnPlace](NameLanding.form) resolves
the backward displacement (-263), both null exits and the loop branches
even with an appended image. Neither `brFold` CALL is executed.

[The input bound](NameBound.form) is a zero byte at a specified offset of
the right key, not a supplied comparison or stopping point. Both wrapped
cursor ranges through that offset must be clear of the two frames and
the nested link. [vnBound](NameBound.form) constructs the first mismatch
or shared terminator from entry bytes. [vsTrace](NameInvoke.form) preserves
those observations across the wrapper stores and CALL. The result is 1
exactly on a shared terminator after equal nonzero pairs with neither
initial pointer null. A null pointer or unequal byte returns 0.

| Path | Instructions from `brCompare` | Instructions from `brEq` |
| --- | ---: | ---: |
| First pointer null | 13 | 26 |
| Only the second pointer null | 17 | 30 |
| **k** equal nonzero pairs, then mismatch or shared zero | `31 + 23k` | `44 + 23k` |

[vsRun](NamePair.form) joins the actual CALL to [the comparison](NameRun.form)
and [the wrapper return](NameReturn.form). Each terminal pair takes 14
instructions from loop head to the result MOV, then three through RET.
The result spill and reload, LEAVE and second RET take four more. The
returned RAX equals the [reflected result](NameReflect.form), RBP and
RSP are restored as specified, the world is unchanged and RAM agrees
outside the two frames and pushed link. The proof requires byte RAM,
bounded ABI inputs, 104 bytes below entry RSP, bounded resident text, and
the original return word for an internal return. It does not establish
that a particular caller supplied a terminated literal or connect the
Canvas CALL by itself. Controls change both code and RX operands, reapprove
wrong bodies and flows, and challenge the read address, links and clocks.

### Canvas: full loaded search and both returns

[canvasNamedSearch](TagLoaded.form) starts at `brCanvas` entry. It executes
**any finite node count**, not just the first tag. It checks the actual
reflected Canvas, equality and comparison procedures against one machine
history. The closed source job includes `brFold`, which exact comparison
never executes. Independent jobs still check all 31 Paint procedures.

[tagResident](TagResident.form) decodes the adjacent comparison pair and
Canvas from the same input RAM, with the [35,797-byte interval](TagWidth.form)
between them. Both CALLs land at ordinal 57 in the prefix. Their return
addresses are Canvas entry + 90 and + 134. The nested comparison resumes
at comparison entry + 263. The five internal edges, both LEAs and all
three return words use this same linked image. The literal job quotes the
approved `bpHtml` and `bpBody` declarations. [wxSafe](TagLiteral.form)
derives the terminating reads from the resident five-byte strings and
word bounds, including the fourth advance. The adapter independently
checks the executable's literal bytes, symbols and relocations.

[wqBound](TagBound.form) constructs a [walk](TagWalk.form) by induction
on count and on the terminated keys. Neither the caller nor a callback
chooses a match, a color, a stopping index or a duration. [wrSource](TagMeaning.form)
uses that walk to run the original reflected loop and test cuts.
[wsLoop](TagLoop.form) carries the changed stack RAM over each backedge.
[wsRun](TagRun.form) includes all ten prologue instructions and the real
LEAVE and RET. [tagAgreement](TagMatch.form) proves the same color in RAX
and at the source return, at most `0xffffff`. RBP is restored, RSP advances
by eight, the world is unchanged, and returned byte RAM agrees outside
the caller-private comparison and Canvas stack region. The source map
is unchanged. An internal return checks the physical word. A top-level
return stops at local site 57 (white) or 60 (found).

Exact instruction counts from the loop head are additive:

| Stage | Steps |
| --- | ---: |
| Zero count, through white RET | 7 |
| Live count through first argument reload | 11 |
| HTML hit, to color test | `E₁ + 5` |
| HTML miss, to color test or double miss | `E₁ + 9 + E₂ + 5` |
| Matching tag, fill ≤ `0xffffff`, through found RET | 10 |
| Matching tag with larger fill, to advance | 7 |
| Advance including the backedge, after rejection or double miss | 11 |

Each E includes the CALL plus the corresponding `brEq` count above.
A miss on both tags never loads the fill. The first acceptable matched
fill wins. Otherwise the cursor advances by 512 in word arithmetic and
the count decreases by one. The zero-count fallback is white.

Bounds and exclusions are explicit: [VdEntry](CanvasStart.form), 184 bytes
below entry RSP, the incoming link for a nested return, bounded resident
text and keys, and [disjointness](TagLimit.form) for the two fields and
candidate name bytes through index four at each original node. The
more general `canvasLoadedSearch` accepts other bounded terminated keys.
Neither result by itself connects a nonempty search to its caller's Fill,
proves the loader, or settles arbitrary aliasing. Controls reapprove
wrong calls and color tests, change operands with matching RX, and
challenge literal bytes, stack links, returned values, source count and
the nested CALL duration.

## Concrete documents, every pixel

Before publication [document_proof.py](document_proof.py) starts the same
private executable in `--renderer` mode. [DocumentSpec.form](DocumentSpec.form)
defines a 131-byte HTML/CSS grammar with three independent decimal digits:
`max-width:3M0px`, `height:1H0px`, `background:#19ac7C`. It checks every
input byte, the centered width (odd spare pixel on the right), clipped height
and all four BGR0 channels at every coordinate, including the background.
The bridge checks the request and reply framing, quotes the raw input and
losslessly encodes the returned surface. It re-expands and compares the bytes
before asking Form to check `DocChecked`. No expected coordinates come from
the renderer's reported boxes or display list.

The six required opens cover 388,184 pixels, including narrow, exact-fit,
odd-gutter, even-gutter and clipped cases. The proof is of these observed
input/output relations, not all executions or parser/layout correctness.
`document_proof.check_reply(source, request, response)` also returns a
replayable Form proof for an externally supplied pair in this family, without
attesting which program produced it. The process invocation, raw-byte bridge
and quotation are trusted. The executable must still match the checked image
after the last transaction. An error leaves the previous publication intact.

In a separate instrumented link, each of the six opens reached the ordinary
immediate path with zero error, selection, search match, hover, focus and
status. Every list consisted of a body box and a div box in that order.
All twelve draws satisfied the visible solid guards. All six uninstrumented
replies matched the instrumented ones byte for byte. This is an observation
that the path is exercised, not a proof that layout establishes its premises.

```sh
python3 -B browser/build.py
python3 -B -Werror -m unittest browser.test_native browser.test_machine_proof browser.test_lowering_proof browser.test_document_proof
```

## PNG input and snapshots

The same architecture includes 12 codec laws. For example, `bitmapCapacity`
checks dimension and byte limits, `deflateWindow` the back-reference guard,
and `pngBitLimit` the check before a packed output store. `paethComposition`
applies the reflected predictor to the actual reflected distance calculation,
not a postulated callback. It checks the choice and tie order against the
three independent distances under saturating subtraction. Changing either
procedure and proposing fresh flows must still fail that theorem.

These are not proofs that arbitrary PNGs decompress safely or that the
encoder and decoder are inverses. `test_png.py` independently constructs
scanlines, covers all legal color/depth combinations and interlacing, checks
guard regions and rejection, and reads native screenshots with Pillow. The
CLI, persistent agent and Mobile all use the same encoder. The fast Up-filter
and repeated-pixel code favors speed and bounded scratch over compression
ratio. Decode scratch is released after each image. Its upper bound is
128 KiB plus the input and one output-sized region (two for 16-bit input).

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

## Example: fixed-pitch text without accumulated rounding error

At 14.4 px with a `0` glyph advance of 0.600 em, a string of 42 ASCII cells
should advance 362.88 px before rounding. Rounding every cell to 9 px
would instead give 378 px. Form represents the pitch `p` in hundredths of
a pixel and uses the source position `i` within the text node:

```text
edge(i) = floor((i * p + 50) / 100)
step(i) = edge(i + 1) - edge(i)
```

For `p = 864`, the first 42 steps total **363 px**. A resumed run uses
the same edges, rather than starting a new grid at each break. In
[Defaults.form](Defaults.form), `fixedPitch` checks the metric calculation
with a one-pixel floor and `gridMeasure` checks the fractional `ch` bound.
In [Raster.form](Raster.form), `cellChoice` checks when to request a cell
instead of the native advance. `cellEdges` checks the actual `brCellStep`
procedure against the difference above.

`gridSum` goes further: it interprets **the reflected procedure itself**
and proves by induction on a contiguous span that the pen ends on the
specified edge. It assumes the biased numerator advances by `p` without
overflow, subtraction cancels on nondecreasing edges, the initial pen is
on its edge and the caller advances it by the returned step once per cell.
It does not assume the final sum. The native tests check wrapping, literal
spaces, tracking, measurement and panning. The theorem does not establish
the FreeType input, glyph shapes, a caller's indexing, or shaping across
nodes and fallback fonts.

## Example: a cut through a rounded card

Treating a partial draw as a new, narrower box invents a border at the
scroll boundary. [Overflow.form](Overflow.form) retains the original width
and the left cut separately from the visible draw. `cropStep` checks one
ancestor adjustment. For an original horizontal endpoint `u`, a left cut
`c` and a visible interval starting at `x` of width `v`, the mapping is:

```text
project(u) = x + min(v, max(0, u - c))
```

In [Paint.form](Paint.form), `bandSource` and `bandRadius` check the
choice of source width and the input to the radius limit. `bandEdge` and
`overflowWidth` check the projection. `bandBorders` checks the two pairs
of symmetric endpoints and the side fill calls. `bandInterior` checks the
remaining one-row fill or transparent skip. These contracts assume valid
32-bit crop components, a stable node and correct inset and crop inputs.
They do not prove the entire ancestor walk or the shape of every corner.
`test_overflow.py` compares the native clipped rows to crops of the original
cards, including a two-pixel sliver, a transparent middle and both ends of
a pan. It separately checks scaled image sampling and pointer hits.

## Further checked rules

| Source | Examples of constraints on the actual code |
| --- | --- |
| `Core`, `Html`, `Lines` | ASCII folding and the same five whitespace bytes in the HTML and line scanners |
| `Css`, `Defaults`, `Style`, `Media`, `Layer`, `Vars` | Layer priority, winning matching branch of a selector list, variable priority, alignment keywords, line height inheritance, viewport axes, pixel rounding, clamp order, media thresholds and stylesheet budget charging |
| `Layout`, `Tables`, `Flex` | Insets, percentage and maximum widths, nonnegative margin collapse, minimum height, contained image proportions, column allocation, flex basis and shrink limits, row fit, gaps, weighted growth and justification |
| `Lines`, `Raster` | Exact-fit line breaks, whole-scalar cuts, line alignment, run positions and a shared advance for measuring and painting a glyph |
| `Raster`, `Paint` | Framebuffer address, clipped spans and pixel steps, packed integer alpha blend, source sampling, canvas initialization, vertical culling, draw order and solid rectangle dispatch |
| `Actions`, `Selection`, `Find` | Scroll clamping, back-to-front half-open hit tests, visible text, control exclusion and inline search boundaries |

For the exact list, read the `law` lines in the joint profile. The equations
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

## Observed page fidelity, not a theorem

On December 31, 2026, the installed Linux browser loaded the public
`jcode.sh` home page over HTTPS. Its initial content pixels matched a
local capture of the page. The independent reference was Firefox 161.0.1
at one device pixel per CSS pixel, with the same static page assets, web
fonts enabled and scripts disabled. These are mean absolute differences
per RGB channel (0–255) over each full **initial viewport**, excluding the
browser chrome. Lower is closer to that reference. The original and
`ad223bdd9` executable SHA-256 prefixes were `86e7dc1a9ec8` and
`b3014ef75e5d`, respectively.

| Viewport | Before | After |
| --- | ---: | ---: |
| 360 × 680 | 17.04 | 7.88 |
| 1024 × 680 | 10.08 | 4.22 |
| 1440 × 900 | 21.02 | 3.42 |

At 1024 px the main box went from 908 to 860 px wide. The 360 px image
matched Firefox at `(332, 60)`. At 360 px the command scrolled beside a
stationary button and the five links wrapped 2+1+1+1. These observations
do not cover the whole document: lower-page heights differed substantially,
and local font rasters and an unsupported inline icon still differed in the
first viewport. A visible button does not imply a working web script.

There was a memory cost on this fixture. Across ten alternating trials
per executable on the local capture at 1024 × 680, median idle process-tree
PSS went from 21.45 to 30.18 MiB before the first `--agent` screenshot
and from 21.57 to 30.24 MiB after it. Each sample summed Linux
`smaps_rollup` PSS for the parent and renderer 250 ms after the initial
observation or fully drained PNG. Shared-page accounting and host load
can affect these numbers. They are not peaks or estimates for other pages.

The live site can change. The reproducible regression below uses no website
assets or network, and the engine does not select rules by hostname.

## Reproduce and review

Run from the repository root:

```sh
python3 -B browser/build.py
python3 -B - <<'PY'
from pathlib import Path
import subprocess, tempfile
from browser import build, proof_sources
with tempfile.TemporaryDirectory() as tmp:
    source = Path(tmp) / 'form'
    proof_sources.snapshot(source)
    pin = (build.HERE / 'profile.pin').read_text().strip()
    report = subprocess.check_output([build.FORM, '--check', '--architecture',
                                      pin, source / 'Display.form'], text=True)
    build.renderer_receipts(report)
PY
awk '/^law / {print $2}' browser/Profile.form | sort -u | wc -l
python3 -B -Werror browser/test_render_model.py -v
python3 -B -Werror browser/test_overflow.py -v
python3 -B -Werror browser/test_render_model.py --all-widths
python3 -B -Werror browser/test_flow.py -v
python3 -B -Werror browser/test_lowering_proof.py -v
```

`test_responsive_command_and_card_rows` exercises a layered sheet, inherited
variables, a nested command row and three contained WebP cards. It checks
both sides of the 400 px and 427 px content thresholds after resizing,
including every pixel in the card area. Other native tests check one-sided
auto margins, scrolled borders, exact-fit wrapping, all 256 alpha weights,
clipped image scaling, and clicks immediately before and on a shared edge.
The rejection tests
change instructions in private source copies, propose new flows without
the approval footer, and require the **specific theorem** to fail before any
assembly is written. A stronger test changes the shared model and all four
centering calculations to divide by three. They agree with one another,
but `gutterBalance` still fails. Another changes the half-pixel bias in both
`brCellStep` and its local model. `gridSum` rejects the matching error.
The band tests mutate the crop packing, radius input, projection, inner
right edge and fill height individually. A separate test removes a law and
updates the byte digest while retaining the approved key. Form must reject
the smaller job.

The `Display` source seal includes transitive imports from `FormLang` and
the kernel's word and access libraries. `proof_sources.py` stages these as
ordinary siblings. The build uses `Display` to report the renderer terms,
not to change the `Core`-first order or split the assembly set. Missing,
repeated or axiom-dependent receipts block publication. Concrete controls
change multiplication, stride, channel order, the last-byte observation and
notice separation after refreshing the proposal.

The entire production Form graph requires `2:PROFILE_SHA:CONTRACT_KEY` plus the
ordered module list. The first digest covers the complete `Profile.form`,
including its footer. The second binds the mathematical job independently
of the implementation source hashes. Neither digest is generated in the build. For a new rule, review the equation, the callee and continuation order,
and the counterexample before approving a new key. Follow the
[architecture contract procedure](../docs/FORM-LANGUAGE.md#ordinary-procedure-models)
on a private copy. `flow.py` proposes only the portion **before** the footer.
