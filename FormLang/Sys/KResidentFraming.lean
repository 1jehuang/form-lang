import FormLang.Sys.KResident

/-!
# Exact resident framing

Characterize the executable parser by a canonical serialization. This covers
both directions, including the terminal mask at EOF, acknowledgement bytes,
round markers, and the loop's finite recursion bound.
-/
namespace FormLang.Sys.KResident
open KService

theorem putLE_length (w n : Nat) : (putLE w n).length = w := by
  induction w generalizing n <;> simp_all [putLE]

theorem getLE_putLE (w n : Nat) (bs : Bytes) (fits : n < 256^w) :
    getLE w (putLE w n ++ bs) = some (n, bs) := by
  induction w generalizing n with
  | zero => simp at fits; simp [putLE, getLE, fits]
  | succ w ih =>
    rw [Nat.pow_succ] at fits
    rw [putLE, List.cons_append, getLE, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr fits)]
    simp [Nat.mod_add_div]

theorem getLE_iff {w n : Nat} {bs rest : Bytes} :
    getLE w bs = some (n, rest) ↔ n < 256^w ∧ bs = putLE w n ++ rest := by
  refine ⟨?_, fun ⟨fits, eq⟩ => eq ▸ getLE_putLE _ _ _ fits⟩
  intro ok
  induction w generalizing n bs with
  | zero => simp [getLE] at ok; simp [putLE, ← ok.1, ok.2]
  | succ w ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      rw [getLE] at ok
      obtain ⟨⟨m,tail⟩, h, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨fit, rfl⟩ := ih h
      have small : b.toNat < 256 := b.toNat_lt_size
      constructor
      · rw [Nat.pow_succ]; omega
      · rw [putLE, show (b.toNat + 256*m) / 256 = m by omega, List.cons_append]
        congr 1
        apply UInt8.toNat_inj.mp
        rw [UInt8.toNat_ofNat']; omega

theorem consume_iff {pre bs rest : Bytes} : consume pre bs = some rest ↔ bs = pre ++ rest := by
  induction pre generalizing bs with
  | nil => simp [consume]
  | cons x xs ih =>
    cases bs with
    | nil => simp [consume]
    | cons y ys => by_cases e : x = y <;> simp [consume, ih, e, Ne.symm]

private theorem fields_iff {read : Bytes → Option (α × Bytes)} {put : α → Bytes}
    {fits : α → Prop} (field : ∀ {bs x tail}, read bs = some (x, tail) ↔ fits x ∧ bs = put x ++ tail)
    {is : List Nat} {xs : List (Nat × α)} {bs rest : Bytes} :
    readFields read is bs = some (xs, rest) ↔ xs.map Prod.fst = is ∧
      (∀ p ∈ xs, fits p.2) ∧ bs = xs.flatMap (fun p => put p.2) ++ rest := by
  induction is generalizing xs bs with
  | nil => cases xs <;> simp [readFields]
  | cons i is ih =>
    constructor
    · intro ok
      obtain ⟨⟨x,mid⟩, one, more⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨ys,tail⟩, many, eq⟩ := Option.bind_eq_some_iff.mp more
      cases eq
      obtain ⟨fit, rfl⟩ := field.mp one
      obtain ⟨ids, valid, rfl⟩ := ih.mp many
      exact ⟨congrArg (List.cons i) ids, List.forall_mem_cons.mpr ⟨fit, valid⟩,
        (List.append_assoc ..).symm⟩
    · cases xs with
      | nil => simp
      | cons p xs =>
        rintro ⟨ids, valid, rfl⟩
        obtain ⟨rfl, tailIds⟩ := List.cons.inj ids
        have one := field.mpr (And.intro (valid p (by simp))
          (rfl : put p.2 ++ (xs.flatMap (fun q => put q.2) ++ rest) = _))
        have many := ih.mpr ⟨tailIds, fun q h => valid q (List.mem_cons_of_mem p h), rfl⟩
        simp [readFields, one, many]

def fits (a : Account) := a.epoch < 2^64 ∧ a.fuel < 2^64

def putAccount (a : Account) := putLE 8 a.epoch ++ putLE 8 a.fuel

private theorem account_iff {bs a rest} :
    readAccount bs = some (a, rest) ↔ fits a ∧ bs = putAccount a ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨epoch,mid⟩, ep, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨fuel,tail⟩, gas, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨e, rfl⟩ := getLE_iff.mp ep
    obtain ⟨f, rfl⟩ := getLE_iff.mp gas
    exact ⟨⟨e, f⟩, (List.append_assoc ..).symm⟩
  · rintro ⟨⟨e,f⟩, rfl⟩
    simp [readAccount, putAccount, getLE_putLE 8 _ _ e, getLE_putLE 8 _ _ f]

def putPacket (packet : Bytes) := putLE 2 packet.length ++ packet

private theorem packet_iff {bs xs rest} :
    readPacket bs = some (xs, rest) ↔ xs.length ≤ 268 ∧ bs = putPacket xs ++ rest := by
  constructor
  · intro ok
    unfold readPacket at ok
    split at ok <;> try contradiction
    rename_i bounded _ recv
    cases ok
    refine ⟨bounded, ?_⟩
    unfold KServiceFraming.receive at recv
    split at recv
    · rename_i lo hi body
      split at recv
      case isFalse => cases recv
      dsimp only at recv
      split at recv <;> try contradiction
      rename_i full
      cases recv
      have size : putLE 2 (KServiceFraming.size lo hi) = [lo,hi] := by
        have l : lo.toNat < 256 := lo.toNat_lt_size
        have h : hi.toNat < 256 := hi.toNat_lt_size
        simp only [KServiceFraming.size, putLE, List.cons.injEq, and_true,
          ← UInt8.toNat_inj, UInt8.toNat_ofNat']
        omega
      rw [putPacket, full, size, List.append_assoc, List.take_append_drop]
      rfl
    · contradiction
  · rintro ⟨bound, rfl⟩
    unfold readPacket
    rw [show putPacket xs = KServiceFraming.frame xs bound by rfl,
      KServiceFraming.roundtrip xs rest bound]

structure Header.Valid (h : Header) : Prop where
  nonce : h.nonce ≠ 0
  nonceFits : h.nonce < 2^64
  enabled : h.enabled ≠ 0
  maskFits : h.enabled < 2^16
  ids : h.accounts.map Prod.fst = owners h.enabled
  balances : ∀ p ∈ h.accounts, fits p.2

def Header.bytes (h : Header) := putLE 8 h.nonce ++ putLE 2 h.enabled ++
  h.accounts.flatMap (fun p => putAccount p.2)

theorem readHeader_iff {bs h rest} :
    readHeader bs = some (h, rest) ↔ h.Valid ∧ bs = h.bytes ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨n,mid⟩, nonce, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨m,body⟩, mask, valid⟩ := Option.bind_eq_some_iff.mp more
    dsimp only at valid
    split at valid <;> try contradiction
    rename_i nz
    obtain ⟨⟨xs,tail⟩, rows, eq⟩ := Option.bind_eq_some_iff.mp valid
    cases eq
    obtain ⟨nf, rfl⟩ := getLE_iff.mp nonce
    obtain ⟨mf, rfl⟩ := getLE_iff.mp mask
    obtain ⟨ids, balances, rfl⟩ := (fields_iff account_iff).mp rows
    exact ⟨⟨fun e => nz (.inl e), nf, fun e => nz (.inr e), mf, ids, balances⟩,
      by simp [Header.bytes]⟩
  · rintro ⟨ok, rfl⟩
    have rows := (fields_iff account_iff (rest := rest)).mpr ⟨ok.ids, ok.balances, rfl⟩
    simp [readHeader, Header.bytes, getLE_putLE 8 _ _ ok.nonceFits,
      getLE_putLE 2 _ _ ok.maskFits, ok.nonce, ok.enabled, rows]

structure Batch.Valid (h : Header) (s : State) (b : Batch) : Prop where
  nonempty : b.mask ≠ 0
  subset : b.mask &&& h.enabled = b.mask
  maskFits : b.mask < 2^16
  ids : b.packets.map Prod.fst = owners b.mask
  sizes : ∀ p ∈ b.packets, p.2.length ≤ 268
  room : s.count + (b.order s).length < 2^64

def Batch.bytes (b : Batch) := putLE 2 b.mask ++ b.packets.flatMap (fun p => putPacket p.2)

theorem readBatch_iff {h s bs b rest} :
    readBatch h s bs = some (b, rest) ↔ b.Valid h s ∧ bs = b.bytes ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨m,body⟩, mask, valid⟩ := Option.bind_eq_some_iff.mp ok
    dsimp only at valid
    split at valid <;> try contradiction
    rename_i allowed
    obtain ⟨⟨xs,tail⟩, rows, eq⟩ := Option.bind_eq_some_iff.mp valid
    dsimp only at eq
    split at eq <;> try contradiction
    rename_i room
    cases eq
    obtain ⟨mf, rfl⟩ := getLE_iff.mp mask
    obtain ⟨ids, sizes, rfl⟩ := (fields_iff packet_iff).mp rows
    exact ⟨⟨fun e => allowed (.inl e), Decidable.byContradiction (fun e => allowed (.inr e)),
      mf, ids, sizes, room⟩, (List.append_assoc ..).symm⟩
  · rintro ⟨ok, rfl⟩
    have rows := (fields_iff packet_iff (rest := rest)).mpr ⟨ok.ids, ok.sizes, rfl⟩
    simp [readBatch, Batch.bytes, getLE_putLE 2 _ _ ok.maskFits,
      ok.nonempty, ok.subset, rows, ok.room]

theorem readTurn_iff {h s bs t rest} :
    readTurn h s bs = some (t, rest) ↔
      ∃ b : Batch, b.Valid h s ∧ t = play s b ∧ bs = b.bytes ++ t.acks h.nonce ++ rest := by
  constructor
  · intro ok
    obtain ⟨⟨b,mid⟩, parsed, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨tail, consumed, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨valid, rfl⟩ := readBatch_iff.mp parsed
    rw [consume_iff.mp consumed]
    exact ⟨b, valid, rfl, (List.append_assoc ..).symm⟩
  · rintro ⟨b, valid, rfl, rfl⟩
    have batch := (readBatch_iff (rest := (play s b).acks h.nonce ++ rest)).mpr ⟨valid, rfl⟩
    have ack := (consume_iff (pre := (play s b).acks h.nonce) (rest := rest)).mpr rfl
    simp [readTurn, batch, ack]

/-- A chronological description of both directions of a capture. `turn`
requires one complete canonical batch followed by exactly its echoed tickets.
No extra input, even a second zero mask, follows `stop`. -/
inductive Dialogue (h : Header) :
    State → Bytes → Bytes → List Batch → List Entry → State → Prop where
  | stop (s) : Dialogue h s [0,0] (done s.count) [] [] s
  | turn {s b bs out rounds es u} (ok : Batch.Valid h s b)
      (more : Dialogue h (play s b).after bs out rounds es u) :
      Dialogue h s (b.bytes ++ (play s b).acks h.nonce ++ bs)
        ((play s b).bytes h.nonce ++ out) (b::rounds) ((play s b).entries ++ es) u

inductive Session : Bytes → Bytes → Header → List Batch → List Entry → State → Prop where
  | run {h bs out rounds es u} (valid : Header.Valid h)
      (trace : Dialogue h h.start bs out rounds es u) :
      Session (h.bytes ++ bs) (h.ready ++ out) h rounds es u

private theorem loop_sound {h k s bs rev result} (ok : loop h k s bs rev = some result) :
    ∃ out rounds es u, Dialogue h s bs out rounds es u ∧ result = rev.reverse ++ out := by
  induction k generalizing s bs rev with
  | zero => contradiction
  | succ k ih =>
    rw [loop] at ok
    split at ok
    · subst bs
      exact ⟨_, _, _, _, .stop _, (Option.some.inj ok).symm⟩
    split at ok <;> try contradiction
    rename_i t rest read
    obtain ⟨b, valid, rfl, rfl⟩ := readTurn_iff.mp read
    obtain ⟨out, rounds, es, u, more, rfl⟩ := ih ok
    exact ⟨_, _, _, _, .turn valid more, by simp⟩

private theorem not_stop {h s bs t rest} (ok : readTurn h s bs = some (t, rest)) : bs ≠ [0,0] := by
  rintro rfl
  contradiction

private theorem Dialogue.complete {h s bs out rounds es u} (d : Dialogue h s bs out rounds es u)
    (rev : Bytes) {k : Nat} (bound : bs.length ≤ k) :
    loop h k s bs rev = some (rev.reverse ++ out) := by
  induction d generalizing rev k with
  | stop => cases k <;> simp_all [loop]
  | @turn s b bs out rounds es u valid more ih =>
    have size : 2 ≤ b.bytes.length := by simp [Batch.bytes, putLE_length]
    simp only [List.length_append] at bound
    cases k with
    | zero => omega
    | succ k =>
      have read := (readTurn_iff (rest := bs)).mpr ⟨b, valid, rfl, rfl⟩
      rw [loop, ite_eq_right (not_stop read), read]
      simpa using ih (((play s b).bytes h.nonce).reverse ++ rev) (k := k) (by omega)

/-- The file comparison oracle accepts exactly canonical transcripts. -/
theorem oracle_iff {input output} : oracle input = some output ↔
    ∃ h rounds es u, Session input output h rounds es u := by
  constructor
  · intro ok
    obtain ⟨⟨h,bs⟩, header, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨valid, rfl⟩ := readHeader_iff.mp header
    obtain ⟨out, rounds, es, u, d, rfl⟩ := loop_sound rest
    rw [List.reverse_reverse]
    exact ⟨_, _, _, _, .run valid d⟩
  · rintro ⟨h, rounds, es, u, session⟩
    cases session with
    | @run _ bs out _ _ _ valid d =>
      have header := (readHeader_iff (rest := bs)).mpr ⟨valid, rfl⟩
      simpa [oracle, header] using d.complete h.ready.reverse (Nat.le_refl bs.length)

private theorem Dialogue.reject_extra {h s bs out rounds es u}
    (d : Dialogue h s bs out rounds es u) {extra : Bytes} (nz : extra ≠ [])
    (rev : Bytes) (k : Nat) : loop h k s (bs ++ extra) rev = none := by
  induction d generalizing rev k with
  | stop =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [loop, ite_eq_right (by simp [nz])]
      rfl
  | @turn s b bs out rounds es u valid _ ih =>
    cases k with
    | zero => rfl
    | succ k =>
      have read := (readTurn_iff (rest := bs ++ extra)).mpr ⟨b, valid, rfl, rfl⟩
      rw [loop, List.append_assoc, ite_eq_right (not_stop read), read]
      exact ih _ _

/-- Even a second well-formed capture cannot be silently appended. -/
theorem no_trailing {input output extra} (ok : oracle input = some output) (nz : extra ≠ []) :
    oracle (input ++ extra) = none := by
  obtain ⟨h, rounds, es, u, session⟩ := oracle_iff.mp ok
  cases session with
  | @run _ bs _ _ _ _ valid d =>
    have read := (readHeader_iff (rest := bs ++ extra)).mpr ⟨valid, rfl⟩
    rw [oracle, List.append_assoc, read]
    exact d.reject_extra nz _ _

end FormLang.Sys.KResident
