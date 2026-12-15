import FormLang.Sys.KResidentHistory
import FormLang.Sys.KReadyProgressRounds

/-!
# Resident oracle end-to-end guarantees

Packets are loaded in ascending bit order. The cyclic service order permutes
those exact packets, preserving every individual owner's submission order.
Acknowledgements are fresh within a capture. Different captures require
externally chosen distinct nonces for cross-capture freshness.
-/
namespace FormLang.Sys.KResident
open KService KServiceSession KReady.Progress

/-- Original payloads in input order, before applying the scheduler. -/
def Batch.submitted (b : Batch) : List Frame := b.packets.map fun p => ⟨p.1,p.2⟩

private theorem lookup_row {xs : List (Nat × Bytes)} (unique : (xs.map Prod.fst).Nodup)
    {p} (mem : p ∈ xs) : xs.lookup p.1 = some p.2 := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | h
    · exact List.lookup_cons_self
    · have ne : p.1 ≠ q.1 := fun eq => fresh (List.mem_map.mpr ⟨p,h,eq⟩)
      rw [List.lookup_cons, beq_eq_false_iff_ne.mpr ne]
      exact ih rest h

private theorem Batch.Valid.reconstruct {h s b} (ok : Batch.Valid h s b) :
    b.submitted = (owners b.mask).map fun i => Frame.mk i ((b.packets.lookup i).getD []) := by
  have unique : (b.packets.map Prod.fst).Nodup := by
    rw [ok.ids]; exact List.filter_sublist.nodup List.nodup_range
  rw [← ok.ids, List.map_map]
  apply List.map_congr_left
  intro p hp
  simp [lookup_row unique hp]

theorem Batch.Valid.permutation {h s b} (ok : Batch.Valid h s b) :
    ((play s b).entries.map Entry.frame).Perm b.submitted := by
  rw [play_frames, ok.reconstruct]
  exact (maskOrder_perm s.cursor b.mask).map _

private theorem one_owner {xs ys : List Nat} (p : xs.Perm ys) (i : Nat) :
    (xs.filter fun j => i == j) = (ys.filter fun j => i == j) := by
  have all (zs : List Nat) : zs.Pairwise (fun _ _ => True) := List.pairwise_of_forall fun _ _ => trivial
  apply List.Perm.eq_of_pairwise _ (all _) (all _) (p.filter _)
  intro a b ha hb _ _
  exact (beq_iff_eq.mp (List.mem_filter.mp ha).2).symm.trans (beq_iff_eq.mp (List.mem_filter.mp hb).2)

private theorem Batch.Valid.projection {h s b} (ok : Batch.Valid h s b) (i : Nat) :
    (owned i (play s b).entries).map Entry.frame = b.submitted.filter (fun f => i == f.owner) := by
  have eq := one_owner (maskOrder_perm s.cursor b.mask) i
  rw [ok.reconstruct, List.filter_map]
  change (((play s b).entries.filter ((fun f : Frame => i == f.owner) ∘ Entry.frame)).map _) = _
  rw [← List.filter_map, play_frames, Batch.frames, List.filter_map]
  exact congrArg (List.map (fun j => Frame.mk j ((b.packets.lookup j).getD []))) eq

private theorem Dialogue.submitted {h s bs out rounds es u} (d : Dialogue h s bs out rounds es u) :
    (es.map Entry.frame).Perm (rounds.flatMap Batch.submitted) ∧
      ∀ i, (owned i es).map Entry.frame = (rounds.flatMap Batch.submitted).filter (fun f => i == f.owner) := by
  induction d with
  | stop => exact ⟨.nil, fun _ => rfl⟩
  | turn ok _ ih =>
    rw [List.map_append, List.flatMap_cons]
    refine ⟨ok.permutation.append ih.1, fun i => ?_⟩
    rw [owned, List.filter_append, List.map_append, List.filter_append]
    exact congr (congrArg List.append (ok.projection i)) (ih.2 i)

/-- No loss, duplication, replacement by an empty default, or change to an
owner's own submission order, even across multiple wraps of the cursor. -/
theorem Session.submitted {input output h rounds es u} (run : Session input output h rounds es u) :
    (es.map Entry.frame).Perm (rounds.flatMap Batch.submitted) ∧
      ∀ i, (owned i es).map Entry.frame = (rounds.flatMap Batch.submitted).filter (fun f => i == f.owner) := by
  cases run with | run _ d => exact d.submitted

theorem Session.owner_view {a b h rs es u c d k ss fs v i}
    (left : Session a b h rs es u) (right : Session c d k ss fs v)
    (initial : bank h.accounts i = bank k.accounts i)
    (visible : (rs.flatMap Batch.submitted).filter (fun f => i == f.owner) =
      (ss.flatMap Batch.submitted).filter (fun f => i == f.owner)) :
    observation i es (bank u.accounts) = observation i fs (bank v.accounts) :=
  left.noninterference right initial (by rw [left.submitted.2, right.submitted.2, visible])

private theorem Batch.Valid.channel {h s b} (ok : Batch.Valid h s b) {e}
    (mem : e ∈ (play s b).entries) :
    e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner ∧ e.frame.packet.length ≤ 268 := by
  have src := ok.permutation.mem_iff.mp (List.mem_map_of_mem mem)
  obtain ⟨⟨i,bs⟩, row, eq⟩ := List.mem_map.mp src
  have bit : i ∈ owners b.mask := by rw [← ok.ids]; exact List.mem_map_of_mem row
  obtain ⟨idx,flag⟩ := List.mem_filter.mp bit
  have set := maskFlag_ne.mp (bne_iff_ne.mp flag)
  have enabled := congrArg (fun m => m.testBit i) ok.subset
  simp [Nat.testBit_and, set] at enabled
  rw [← eq]
  exact ⟨List.mem_range.mp idx, enabled, ok.sizes _ row⟩

theorem Session.channels {input output h rounds es u} (run : Session input output h rounds es u) :
    ∀ e ∈ es, e.frame.owner < 16 ∧ h.enabled.testBit e.frame.owner ∧ e.frame.packet.length ≤ 268 := by
  cases run with
  | run _ d =>
    generalize h.start = s at d
    induction d with
    | stop => simp
    | turn ok _ ih => exact List.forall_mem_append.mpr ⟨fun _ mem => ok.channel mem, ih⟩

private theorem Dialogue.count_bound {h s bs out rounds es u} (d : Dialogue h s bs out rounds es u)
    (small : s.count < 2^64) : u.count < 2^64 := by
  induction d with
  | stop => exact small
  | turn ok _ ih => exact ih ok.room

theorem Session.numbers {input output h rounds es u} (run : Session input output h rounds es u) :
    u.count = es.length ∧ u.count < 2^64 ∧ es.map Entry.number = List.range' 1 es.length := by
  obtain ⟨count, order⟩ := run.history.numbers
  refine ⟨by simpa using count, ?_, order⟩
  cases run with | run _ d => exact d.count_bound (by change 0 < 2^64; decide)

/-- Read one acknowledgement, leaving the rest of the capture for the next field. -/
def readTicket (bs : Bytes) : Option (Nat × Nat × Nat × Bytes) := do
  let (nonce, bs) ← getLE 8 bs
  let (number, bs) ← getLE 8 bs
  let owner::bs := bs | none
  return (nonce, number, owner.toNat, bs)

def readReply (bs : Bytes) : Option (Nat × Nat × Nat × Response × Account × Bytes) := do
  let (nonce, number, owner, bs) ← readTicket bs
  let tag::value::bs := bs | none
  let response ← KServiceABI.decode (tag,value)
  let (account, rest) ← readAccount bs
  return (nonce, number, owner, response, account, rest)

theorem Session.ack_exact {input output h rounds es u e} (run : Session input output h rounds es u)
    (mem : e ∈ es) (tail : Bytes) :
    readTicket (e.ack h.nonce ++ tail) = some (h.nonce, e.number, e.frame.owner, tail) := by
  have nonce : h.nonce < 2^64 := by cases run with | run valid _ => exact valid.nonceFits
  have owner : e.frame.owner < 2^8 := Nat.lt_trans (run.channels _ mem).1 (by decide)
  obtain ⟨count, bound, eq⟩ := run.numbers
  have num : e.number ∈ es.map Entry.number := List.mem_map_of_mem mem
  rw [eq, List.mem_range'] at num
  obtain ⟨i, lt, pos⟩ := num
  have fit : e.number < 2^64 := by omega
  simp [Entry.ack, ticket, readTicket, getLE_putLE 8 _ _ nonce,
    getLE_putLE 8 _ _ fit, Nat.mod_eq_of_lt owner]

/-- Every field of a reply round-trips, with no truncation and
no dependency on the next record or framing marker. -/
theorem Session.reply_exact {input output h rounds es u e} (run : Session input output h rounds es u)
    (mem : e ∈ es) (tail : Bytes) : readReply (e.bytes h.nonce ++ tail) =
      some (h.nonce, e.number, e.frame.owner, e.response, e.post, tail) := by
  obtain ⟨epoch, fuel⟩ := run.bounded.1 _ mem
  have reply : KServiceABI.decode (KServiceABI.encode e.response) = some e.response :=
    KServiceABI.canonical.mpr rfl
  simp only [Entry.bytes, List.append_assoc]
  rw [readReply, run.ack_exact mem]
  simp [reply, readAccount, getLE_putLE 8 _ _ epoch, getLE_putLE 8 _ _ fuel]

/-- Freshness is about the serialized 17-byte echo, not just a logical count. -/
theorem Session.fresh {input output h rounds es u} (run : Session input output h rounds es u) :
    (es.map (Entry.ack h.nonce)).Nodup := by
  have nd : (es.map Entry.number).Nodup := by rw [run.numbers.2.2]; exact List.nodup_range'
  apply List.pairwise_map.mpr
  apply (List.pairwise_map.mp nd).imp_of_mem
  intro e f he hf different eq
  have same := run.ack_exact he []
  rw [eq, run.ack_exact hf] at same
  exact different (congrArg (fun p => p.2.1) (Option.some.inj same)).symm

theorem Session.distinct_nonce {a b h rs es u c d k ss fs v e f}
    (left : Session a b h rs es u) (right : Session c d k ss fs v)
    (different : h.nonce ≠ k.nonce) (he : e ∈ es) (hf : f ∈ fs) :
    e.ack h.nonce ≠ f.ack k.nonce := by
  intro eq
  have same := left.ack_exact he []
  rw [eq, right.ack_exact hf] at same
  exact different (congrArg Prod.fst (Option.some.inj same)).symm

theorem Entry.length (e : Entry) (nonce : Nat) :
    (e.ack nonce).length = 17 ∧ (e.bytes nonce).length = 35 := by
  simp [Entry.bytes, Entry.ack, ticket, putLE_length]

private theorem entries_length (es : List Entry) (nonce : Nat) :
    (es.flatMap (Entry.bytes nonce)).length = 35 * es.length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [List.flatMap_cons, List.length_append, (e.length nonce).2, ih, List.length_cons]
    omega

private theorem marker_length (bs : ByteArray) : bs.toList.length = bs.size := by
  have len (i : Nat) (acc : Bytes) :
      (ByteArray.toList.loop bs i acc).length = bs.size - i + acc.length := by
    induction i, acc using ByteArray.toList.loop.induct bs with
    | case1 i acc h ih => rw [ByteArray.toList.loop.eq_def, ite_eq_left h, ih, List.length_cons]; omega
    | case2 i acc h => rw [ByteArray.toList.loop.eq_def, ite_eq_right h, List.length_reverse]; omega
  simpa [ByteArray.toList] using len 0 []

private theorem Dialogue.output_length {h s bs out rounds es u} (d : Dialogue h s bs out rounds es u) :
    out.length = 12 + 35*es.length + 12*rounds.length := by
  induction d with
  | stop => rw [done, List.length_append, marker_length, putLE_length]; rfl
  | turn _ _ ih =>
    simp only [Turn.bytes, List.length_append, putLE_length, List.length_cons, entries_length,
      marker_length, show "NEXT".toUTF8.size = 4 by decide]
    omega

theorem Session.output_length {input output h rounds es u} (run : Session input output h rounds es u) :
    output.length = 32 + 35*es.length + 12*rounds.length := by
  cases run with
  | run _ d =>
    rw [List.length_append, d.output_length, Header.ready, List.length_append, putLE_length,
      marker_length, show "FORM16\nREADY".toUTF8.size = 12 by decide]
    omega

/-- Starting directly from the executable used by the binary comparator,
recover the exact two byte streams, a compiled service run over all submitted
frames, and globally fresh acknowledgements. The session witness also supports
`Session.owner_view`, `Session.reply_exact` and `History.accounting`. -/
theorem oracle_refines {input output} (ok : oracle input = some output) :
    ∃ h rounds es u, Session input output h rounds es u ∧
      (es.map Entry.frame).Perm (rounds.flatMap Batch.submitted) ∧
      Run (bank h.accounts) (es.map Entry.frame) (es.map Entry.receipt) (bank u.accounts) ∧
      u.count = es.length ∧ u.count < 2^64 ∧ (es.map (Entry.ack h.nonce)).Nodup ∧
      output.length = 32 + 35*es.length + 12*rounds.length := by
  obtain ⟨h, rounds, es, u, run⟩ := oracle_iff.mp ok
  exact ⟨h, rounds, es, u, run, run.submitted.1, run.refines, run.numbers.1,
    run.numbers.2.1, run.fresh, run.output_length⟩

/-- The pure success guard used by `scripts/kernel/Oracle.lean` on an input
and output file. Reading the files faithfully is an external assumption. -/
theorem comparator_iff (raw actual : ByteArray) :
    (∃ bs, oracle raw.data.toList = some bs ∧ (actual != bs.toByteArray) = false) ↔
    ∃ h rounds es u, Session raw.data.toList actual.data.toList h rounds es u := by
  constructor
  · rintro ⟨bs, computed, same⟩
    have eq : actual = bs.toByteArray := by simpa using same
    rw [eq, List.toList_data_toByteArray]
    exact oracle_iff.mp computed
  · intro valid
    have eq : actual.data.toList.toByteArray = actual :=
      ByteArray.ext (Array.toList_inj.mp List.toList_data_toByteArray)
    exact ⟨_, oracle_iff.mpr valid, by simp [eq]⟩

/-- A wrong, missing or stale acknowledgement prevents continuation, even
if a valid later round and stop marker are present in `tail`. -/
theorem refuse_ack {h s b} (ok : Batch.Valid h s b) (tail : Bytes)
    (bad : ∀ rest, tail ≠ (play s b).acks h.nonce ++ rest) (rev : Bytes) (k : Nat) :
    loop h k s (b.bytes ++ tail) rev = none := by
  have parsed := (readBatch_iff (rest := tail)).mpr ⟨ok, rfl⟩
  have fail : consume ((play s b).acks h.nonce) tail = none := by
    cases eq : consume ((play s b).acks h.nonce) tail with
    | none => rfl
    | some rest => exact (bad rest (consume_iff.mp eq)).elim
  have notStop : b.bytes ++ tail ≠ [0,0] := by
    intro eq
    rw [eq] at parsed
    contradiction
  cases k with
  | zero => rfl
  | succ k => simp [loop, notStop, readTurn, parsed, fail]

/- Empty packets are malformed service requests, not invalid envelopes.
The owner-1 response must reject without modifying epoch 9 or fuel 17. -/
private def seed : Header := ⟨258, 2, [(1, ⟨9,17⟩)]⟩
private def emptyRound : Bytes := [2,0,0,0]
private def echo1 := ticket 258 1 1
private def first := seed.bytes ++ emptyRound

#guard oracle (seed.bytes ++ [0,0]) == some (seed.ready ++ done 0)
#guard oracle (first ++ echo1 ++ [0,0]) == some (seed.ready ++ echo1 ++ [0,0] ++
  putLE 8 9 ++ putLE 8 17 ++ "NEXT".toUTF8.toList ++ putLE 8 1 ++ done 1)
#guard oracle ({ seed with nonce := 0 }.bytes ++ [0,0]) == none
#guard oracle (putLE 8 258 ++ [0,0,0,0]) == none
#guard oracle (seed.bytes ++ [1,0,0,0] ++ ticket 258 1 0 ++ [0,0]) == none
#guard oracle (seed.bytes ++ [2,0,13,1] ++ List.replicate 269 0 ++ echo1 ++ [0,0]) == none
#guard oracle (seed.bytes ++ [2,0,3,0,0]) == none
#guard oracle (first ++ [0,0]) == none
#guard oracle (first ++ ticket 259 1 1 ++ [0,0]) == none
#guard oracle (first ++ ticket 258 1 0 ++ [0,0]) == none
#guard oracle (first ++ echo1 ++ emptyRound ++ echo1 ++ [0,0]) == none
#guard oracle (first ++ echo1) == none
#guard oracle (first ++ echo1 ++ [0,0,0]) == none
#guard (readBatch seed { seed.start with count := 2^64-1 } emptyRound).isNone

end FormLang.Sys.KResident
