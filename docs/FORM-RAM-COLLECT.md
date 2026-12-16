# In-place term collection in native Form

`RamCollectTerm.ram_collect_term` is the physical-root client. For a global
whose old value is `A r`, it proves all three facts:

* the relocated global word is `A (F r)`, not the slot number `F r`;
* that word passes both range checks, `A 0 <= q < A (F n)`;
* if `RIRep` decoded `t : KT` at `A r` before the move, it decodes the same
  `t` at `A (F r)` in the final move RAM.

The conclusion is curried over the two global walks by `RcRelocated`.
`RamCollectGlobal.ram_collect_global` gives the analogous result for any
`TermHeap.HeapEval` algebra. `RamCollectCold.ram_collect_cold` separately
preserves a bounded `HeapEval` across the cold sweep and rules out every
nonzero node key, without constraints on the stale memo payload.

## Contract and proof

`A` enumerates six-word record bases, `n` is the original slot count, `R k`
is flat RAM before moving slot `k`, and `F k` is the destination cursor in
slots. Addresses and words use `Nat.Count`. The instance in
`bootstrap/term.form` starts at 2600000. `RcSix` specifies successor by six,
`RcLayout` natural addresses. `rc_gap`, `rc_disjoint`, `rc_bounded_word` and
`rc_heap_end` prove separation, field bounds given `A n <= limit`, and no
increase in end address. These are exact, nonwrapping arithmetic statements.
The caller supplies representable address streams, original capacity, safe
watermark arithmetic and valid loop extents. This is not a proof of the
host's fixed-width instructions or the fuel charge.

1. **Unmark and seed.** `rc_unmark` proves every old `+3` is zero after
   the ascending raw zero stores. `RcRoots` uses `G i` for the global word
   address (10000 plus `i`, with `m = 2 * globals` in the program). Each
   seed stores one at the pointed-to record's `+3`. `rc_seed` handles
   duplicates. Reachability preservation does not require minimal marking,
   so the main theorem needs no assumption that unmark succeeded.
2. **Trace.** `RcTrace` gives the per-step descending relation on link RAM
   `T`, with an immutable payload view `R zeroN`. Skip on zero or small tag,
   otherwise paint both raw child addresses in order, including equal
   children. `rc_keep` and `rc_write` derive the actual `TermHeapMark`
   premises, not a postulated closed mark set. `RcAligned` for the `KT`
   client requires big-tag inputs to point to strictly older aligned slots.
   The generic `HeapEval` supplies that information on its derivation.
3. **Move.** `HeapRank (RcGuard A R n) F` specifies only the counter's
   local skip/increment recurrence from zero, testing the current `R k`
   link. `RcStores` specifies the skip or five ordered whole-memory stores,
   and `RcArg` specifies the two current tag-dependent operand reads.
   `rc_column3` derives the link update from these stores, with no condition
   that destination and source differ. No destination store hits any link.
   `rc_column5` also proves the late free-count load still reads the old
   value. Prefix induction protects unread sources. Suffix induction protects
   both earlier forwarding links and already written payloads. `rc_guard`
   then identifies the actual guard with the frozen final mark. `rc_child_load`
   and `rc_range` give the raw translated value and the child guard bounds
   for an older live child, with the parent cursor as exclusive upper bound.
   The copy relation describes the updates before proving their guard
   obligations, not a claim that arbitrary invalid inputs succeed.
4. **Relocate.** `rc_relocate` reads `[p]` and then `[[p]+3]` from the
   current global-walk RAM `B i` before overwriting `[p]`. `RcAway` keeps
   this link outside the global range. `rc_forward` proves its old-address
   lookup at the end of move. `RamCollectIntern` derives `RIClosed` and
   the tag, free, atom and pair copy laws for `RamInternMove.ri_transport`.
   Its raw forwarding function is `p -> R n (p+3)`, not `F`. No assumption
   of `RICopy`, `HeapMoved` realization or preservation of decoded terms.

The stage boundaries are explicit: seeds use the same global snapshot as
relocation entry, the selected seed word agrees at trace entry, `RcEntry`
identifies trace-exit links with move-entry links in range, and the selected
old link agrees between move exit and relocation entry. Trace uses a padded
history as in `TermHeapMark`, with zero final marks outside the heap and
counter skips there. Payload stability through marking, absence of intervening
global changes and the watermark frame are interface conditions, not derived
by executing the assembler. `rc_walk_payload` and `rc_frame_eval` show how
outside scans and arbitrary changes away from the live triples preserve
`HeapEval`. Reindex, its bucket invariants, the KT free-field frame across
reindex, stack emptiness and complete source/binary execution remain outside
this model. Cold uses bases 2500100 through 2598404 exclusive at stride six
in the program. It invalidates the first key only, not every word.

## Checks and controls

Observed on local `form` SHA-256 `a626f37fe997c88a38aeeffb0d1de57549a7da412de7866d79600c03b353417c`:
all 14 files passed `./form --check` individually (93 theorems). The three
entry files covering the closure are `RamCollectTerm`, `RamCollectCold` and
`RamCollectExamples`. No new primitives or axioms. In the larger clients
constant-family transport along the existing equality `F 0 = 0` keeps a
proof shared. `RcActualRoot` and `RcInternLaw` are types of already proved
theorems, not additional assumptions.

`RamCollectExamples` uses old slot zero dead and slots one and two live,
with base one. The link view starting at old slot one should read 1 and 7.
`rc_positive_links` checks both. `rc_damage_store` proves that clearing the
lower link is an actual one-cell update. `rc_bad_link` proves the later
link still reads 7 but the frame is false. `rc_no_stale_hit` applies the
cold theorem to nonzero key one.

In independent scratch copies, each single first-occurrence change below
exited 1 with `declaration NAME failed type checking` at the listed proof.
These are negative checker observations, distinct from the proved witness.

| Definition | Mutation | NAME |
|---|---|---|
| `RcStores` | forward at `rc3 (A (F k))` instead of `rc3 (A k)` | `rc_column3` |
| `RcStores` | forward bare `F k` instead of `A (F k)` | `rc_column3` |
| `RcStores` | replace the final `+5` store by a zero store to destination `+3` | `rc_column3` |
| `RcArg` | child lookup at `+2` instead of `+3` | `rc_scalar` (first eliminator of the changed branch type) |
| `rcLookup` | global lookup at `+2` instead of `+3` | `rc_relocate` |
| `rc_cold` | change walk values in the signature from `rcZero` to `rcId` | `rc_cold` |
