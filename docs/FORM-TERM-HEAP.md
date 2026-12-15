# Stable term-heap collection: native proof boundary

Check `./form --check FormLang/TermHeap.form`. It imports `TermHeapMark`
and `TermHeapRank`, both over `Nat`. No new axioms or kernel primitives.

## Diagram and instantiation

Use generated `Count` slot numbers, not byte addresses. At a collection
boundary let `n` be the old length. Interpret `H p t a b` as the graph of
the immutable triple at `p < n`, empty outside. Tags 0 and 1 (sort and
variable) have scalar `a`, with `b` copied but ignored by interpretation.
For tags at least 2 both fields are strictly older slots. The implementation
must supply well-formed rows and seed **both** fields of every global
term/type pair. There must be no additional outstanding pointers unless
also seeded and remapped. Sharing and repeated roots are allowed.

* `M k i` is the mark on `i` after scanning `[k,n)` in reverse. `M n r`
  is a seed. `HeapKeep` says marks persist one step. `HeapWrite` says
  visiting a marked parent marks its direct children in that step. Extend
  `M` constantly above `n`. `heap_back` inducts over the distance from a
  write to the child's visit. `heap_mark` lifts this to any finite descending
  `HeapPath`, yielding marks both at visit and at cursor zero. This proves
  inclusion, not absence of extra marks.
* Use `L = M zeroN`, false outside the old heap. `F zeroN = zeroN` and
  `HeapRank L F` specify the local ascending recurrence: skip a dead row
  or advance once for a live one. Continue with skips beyond `n`.
  `heap_bound` proves generated `F i <= i`. `heap_strict` proves
  `F i < F j` for retained `i < j`, even if `j` is the end cursor.
  Thus destinations are below `F n`, never overwrite later unread rows,
  and retain topological order. `heap_injective` reflects equality on
  retained slots. `heap_pointers` gives both directions for seeded roots.
* `HeapMoved H L F` is the least relation containing the two copy formats,
  not a postulated matching heap. `heap_edge_map` maps each edge from a
  retained parent. `heap_root` transports **the same value** from `HeapEval`
  at `r` to `HeapEval` at `F r` by induction on the old derivation. Each
  composite step obtains both child marks and proves both new strict bounds.
  Instantiate the algebra with term constructors or a free-index fold
  (e.g. one-based variable index, sort zero, maximum of the left and the
  tag-adjusted right, using predecessor under a binder). Apply separately
  to each global term and type. No semantic preservation premise is needed.

## Not a machine refinement

The relational results do not require uniqueness of input triples. Reading
these as a canonical term table requires the original canonical, functional
heap and valid old interpretations. The proof does not establish uniqueness
or existence of evaluations for arbitrary relations. A cached value must
already agree with its fold and be copied intact. The implementation must
realize the diagram: clear links, implement the local mark and rank steps,
read source fields before overwriting them, preserve old slot `+3` forwarding
links even when moving into earlier slots, use those links for children and
roots before reuse, and invalidate or rebuild hash and memo state. Address
layout, capacity, overflow, cache arithmetic and actual memory writes are
outside these theorems.
