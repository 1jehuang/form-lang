import FormLang.Sys.KResidentStreamStep
import FormLang.Sys.KResidentProof

/-!
# Exact boundaries of predictor messages

Each private message carries a little-endian u16 followed by exactly one
body. The serial direction has no such prefix and, after each nonzero batch,
expects the ticket prefixes of the records just predicted. These statements
are about complete byte lists, not pipe reads, writes or their timing.
-/
namespace FormLang.Sys.KResident.Stream

theorem header?_iff {bs h} : header? bs = some h ↔ h.Valid ∧ bs = h.bytes := by
  constructor
  · intro ok
    unfold header? at ok
    split at ok <;> try contradiction
    rename_i read
    cases ok
    simpa using readHeader_iff.mp read
  · rintro ⟨valid, rfl⟩
    have read := (readHeader_iff (bs := h.bytes) (rest := [])).mpr ⟨valid, by simp⟩
    simp [header?, read]

theorem step?_stop_iff {h s bs} : step? h s bs = some .stop ↔ bs = [0,0] := by
  constructor
  · intro ok
    unfold step? at ok
    split at ok
    · exact beq_iff_eq.mp (by assumption)
    · split at ok <;> cases ok
  · rintro rfl; rfl

theorem step?_turn_iff {h s bs t} : step? h s bs = some (.turn t) ↔
    ∃ b : Batch, b.Valid h s ∧ t = play s b ∧ bs = b.bytes := by
  constructor
  · intro ok
    unfold step? at ok
    split at ok
    · cases ok
    split at ok <;> try contradiction
    rename_i b read
    cases ok
    obtain ⟨valid, eq⟩ := readBatch_iff.mp read
    exact ⟨b, valid, rfl, by simpa using eq⟩
  · rintro ⟨b, valid, rfl, rfl⟩
    have read := (readBatch_iff (bs := b.bytes) (rest := [])).mpr ⟨valid, by simp⟩
    have ne : b.bytes ≠ [0,0] := by intro e; rw [e] at read; contradiction
    simp [step?, ne, read]

theorem header?_prefix {bs h} (rest : Bytes) : header? bs = some h ↔
    readHeader (bs ++ rest) = some (h, rest) := by
  rw [header?_iff, readHeader_iff, List.append_cancel_right_eq]

/-- The same turn is predicted before its ACKs (or any later bytes) exist. -/
theorem step?_prefix {h s bs t} (rest : Bytes) : step? h s bs = some (.turn t) ↔
    readTurn h s (bs ++ t.acks h.nonce ++ rest) = some (t, rest) := by
  simp only [step?_turn_iff, readTurn_iff, List.append_cancel_right_eq]

private theorem fields_limit {xs : List (Nat × α)} {put : α → Bytes} {m width : Nat}
    (ids : xs.map Prod.fst = owners m) (sizes : ∀ p ∈ xs, (put p.2).length ≤ width) :
    (xs.flatMap fun p => put p.2).length ≤ 16 * width := by
  have count : xs.length ≤ 16 := by
    rw [← List.length_map (f := Prod.fst), ids, owners]
    exact Nat.le_trans (List.length_filter_le ..) (by simp)
  refine Nat.le_trans (m := xs.length * width) ?_ (Nat.mul_le_mul_right _ count)
  clear ids count
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨one, more⟩ := List.forall_mem_cons.mp sizes
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add (ih more) one

theorem header?_bounded {bs h} (ok : header? bs = some h) : bs.length ≤ headerLimit := by
  obtain ⟨valid, rfl⟩ := header?_iff.mp ok
  simp only [Header.bytes, List.length_append, putLE_length, headerLimit]
  exact Nat.add_le_add_left (fields_limit valid.ids (by simp [putAccount, putLE_length])) _

theorem step?_bounded {h s bs step} (ok : step? h s bs = some step) : bs.length ≤ batchLimit := by
  cases step with
  | stop => rw [step?_stop_iff.mp ok]; decide
  | turn t =>
    obtain ⟨b, valid, _, rfl⟩ := step?_turn_iff.mp ok
    simp only [Batch.bytes, List.length_append, putLE_length, batchLimit]
    apply Nat.add_le_add_left
    apply fields_limit valid.ids
    intro p mem
    rw [putPacket, List.length_append, putLE_length]
    exact Nat.add_le_add_left (valid.sizes p mem) 2

def frame (body : Bytes) := putLE 2 body.length ++ body

theorem frame_length (body : Bytes) : (frame body).length = 2 + body.length := by
  rw [frame, List.length_append, putLE_length]

/-- Byte-list specification of reading a length and then that many bytes. -/
def message? (limit : Nat) (wire : Bytes) : Option (Bytes × Bytes) := do
  let (n, bs) ← getLE 2 wire
  if n ≤ limit ∧ n ≤ bs.length then some (bs.take n, bs.drop n) else none

theorem message?_cons (limit : Nat) (lo hi : UInt8) (bs : Bytes) :
    message? limit (lo::hi::bs) =
      let n := lo.toNat + 256 * hi.toNat
      if n ≤ limit ∧ n ≤ bs.length then some (bs.take n, bs.drop n) else none := by
  simp [message?, getLE]

theorem message?_iff {limit wire body rest} (fits : limit < 256^2) :
    message? limit wire = some (body, rest) ↔ body.length ≤ limit ∧ wire = frame body ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨n,bs⟩, read, ok⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at ok
    split at ok <;> try contradiction
    rename_i enough
    cases ok
    rw [frame, List.length_take, Nat.min_eq_left enough.2, List.append_assoc, List.take_append_drop]
    exact ⟨enough.1, (getLE_iff.mp read).2⟩
  · rintro ⟨bound, rfl⟩
    have small := Nat.lt_of_le_of_lt bound fits
    simp [message?, frame, getLE_putLE 2 _ _ small, bound]

theorem header?_framed {body h} (ok : header? body = some h) (rest : Bytes) :
    message? headerLimit (frame body ++ rest) = some (body, rest) :=
  (message?_iff (by decide)).mpr ⟨header?_bounded ok, rfl⟩

theorem step?_framed {h s body step} (ok : step? h s body = some step) (rest : Bytes) :
    message? batchLimit (frame body ++ rest) = some (body, rest) :=
  (message?_iff (by decide)).mpr ⟨step?_bounded ok, rfl⟩

/-- Echo the first 17 bytes of each of `n` consecutive 35-byte records. -/
def echo : Nat → Bytes → Bytes
  | 0, _ => []
  | n+1, bs => bs.take 17 ++ echo n (bs.drop 35)

private theorem echo_records (es : List Entry) (nonce : Nat) (rest : Bytes) :
    echo es.length (es.flatMap (Entry.bytes nonce) ++ rest) = es.flatMap (Entry.ack nonce) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨ack, record⟩ := e.length nonce
    rw [List.length_cons, List.flatMap_cons, List.append_assoc, echo, ← record,
      List.drop_left, ih, List.flatMap_cons]
    simp only [Entry.bytes, List.append_assoc, ← ack, List.take_left]

theorem echo_turn (t : Turn) (nonce : Nat) : echo t.entries.length (t.bytes nonce) = t.acks nonce := by
  rw [Turn.bytes, List.append_assoc, echo_records, Turn.acks]

private theorem packet_count {h s b} (ok : Batch.Valid h s b) :
    (play s b).entries.length = b.packets.length := by
  simpa [Batch.submitted] using ok.permutation.length_eq

theorem echo_batch {h s b} (ok : Batch.Valid h s b) :
    echo b.packets.length ((play s b).bytes h.nonce) = (play s b).acks h.nonce := by
  rw [← packet_count ok, echo_turn]

theorem ready_length (h : Header) : h.ready.length = 20 := by
  rw [Header.ready, List.length_append, putLE_length]; decide +kernel

theorem done_length (n : Nat) : (done n).length = 12 := by
  rw [done, List.length_append, putLE_length]; decide +kernel

/-- The synchronous driver needs only the submitted packet count to know
how many bytes to read, even when inner packets will be rejected. -/
theorem reply_length {h s b} (ok : Batch.Valid h s b) :
    ((play s b).bytes h.nonce).length = 35 * b.packets.length + 12 := by
  have record (e : Entry) := (e.length h.nonce).2
  rw [Turn.bytes, List.length_append, List.length_append, putLE_length,
    show "NEXT".toUTF8.toList.length = 4 by decide +kernel]
  simp [List.length_flatMap, record, List.map_const', List.sum_replicate_nat,
    packet_count ok, Nat.mul_comm]

end FormLang.Sys.KResident.Stream
