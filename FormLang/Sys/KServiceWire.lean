import FormLang.Sys.KService

/-!
# Exact request frames for KService

The channel supplies the tenant separately. No byte authenticates a caller.
A frame is a little-endian u64 epoch, a cancel flag (0 or 1), an input byte,
a little-endian u16 program length and exactly that many bytes (at most 256).
The decoder never takes the length of an untrusted list.
-/
namespace FormLang.Sys.KService.Wire

private def put : Nat → Nat → List UInt8 → List UInt8
  | 0, _, tail => tail
  | w+1, n, tail => UInt8.ofNat n :: put w (n / 256) tail

private def get : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, bytes => some (0, bytes)
  | _+1, [] => none
  | w+1, b::bs => (get w bs).map fun (n, tail) => (b.toNat + 256 * n, tail)

private theorem get_put (w n : Nat) (tail : List UInt8) (h : n < 256^w) :
    get w (put w n tail) = some (n, tail) := by
  induction w generalizing n with
  | zero => simp at h; simp [put, get, h]
  | succ w ih =>
    rw [Nat.pow_succ] at h
    rw [put, get, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    simp [Nat.mod_add_div]

private theorem get_sound {w n : Nat} {bytes tail : List UInt8}
    (h : get w bytes = some (n, tail)) : n < 256^w ∧ put w n tail = bytes := by
  induction w generalizing bytes n with
  | zero => simp [get] at h; simp [← h.1, h.2, put]
  | succ w ih =>
    cases bytes with
    | nil => simp [get] at h
    | cons b bs =>
      rw [get] at h
      cases he : get w bs with
      | none => simp [he] at h
      | some p =>
        obtain ⟨m,rest⟩ := p
        simp [he] at h
        obtain ⟨rfl,rfl⟩ := h
        obtain ⟨hm,eq⟩ := ih he
        have hb : b.toNat < 256 := b.toNat_lt_size
        constructor
        · rw [Nat.pow_succ]; omega
        · rw [put, show (b.toNat + 256 * m) / 256 = m by omega, eq]
          congr 1
          apply UInt8.toNat_inj.mp
          rw [UInt8.toNat_ofNat']; omega

private def exactSize : Nat → List UInt8 → Bool
  | 0, [] => true
  | n+1, _::bs => exactSize n bs
  | _, _ => false

private theorem exactSize_iff (n : Nat) (bs : List UInt8) :
    exactSize n bs = true ↔ bs.length = n := by
  induction n generalizing bs <;> cases bs <;> simp_all [exactSize]

def Representable (q : Request) : Prop := q.epoch < 2^64 ∧ q.code.length ≤ 256

/-- Serialize a `Representable` request. The owner is not transmitted.
As with any fixed-width write, callers must check the limit before encoding:
an out-of-range epoch would be truncated to its low 64 bits. -/
def encode (q : Request) : List UInt8 :=
  put 8 q.epoch ((if q.cancel then 1 else 0) :: q.input :: put 2 q.code.length q.code)

def decode (owner : Nat) (packet : List UInt8) : Option Request := do
  let some (epoch, flag::input::rest) := get 8 packet | none
  let some (size, code) := get 2 rest | none
  if flag ≤ 1 ∧ size ≤ 256 then
    if exactSize size code then some ⟨owner, epoch, input, code, flag == 1⟩ else none
  else none

theorem decode_encode (q : Request) (h : Representable q) :
    decode q.owner (encode q) = some q := by
  have hs : q.code.length < 256^2 := Nat.lt_of_le_of_lt h.2 (by decide)
  unfold decode encode
  rw [get_put _ _ _ h.1]
  simp only [get_put _ _ _ hs, h.2, exactSize_iff, and_true, ite_true]
  cases q with
  | mk owner epoch input code cancel => cases cancel <;> simp

theorem decode_iff {owner : Nat} {packet : List UInt8} {q : Request} :
    decode owner packet = some q ↔ q.owner = owner ∧ Representable q ∧ encode q = packet := by
  constructor
  · intro h
    unfold decode at h
    split at h <;> try contradiction
    rename_i epoch flag input rest he
    split at h <;> try contradiction
    rename_i size code hs
    split at h <;> try contradiction
    rename_i bounds
    split at h <;> try contradiction
    rename_i exactLen
    cases h
    obtain ⟨hepoch, frame⟩ := get_sound he
    have len := (exactSize_iff _ _).mp exactLen
    have hf : flag = 0 ∨ flag = 1 := by
      have : flag.toNat ≤ 1 := bounds.1
      rw [← UInt8.toNat_inj, ← UInt8.toNat_inj]
      change flag.toNat = 0 ∨ flag.toNat = 1
      omega
    refine ⟨rfl, ⟨hepoch, len ▸ bounds.2⟩, ?_⟩
    simp only [encode, len, (get_sound hs).2]
    rcases hf with rfl | rfl <;> exact frame
  · rintro ⟨rfl,h,rfl⟩
    exact decode_encode q h

theorem packet_bound {owner : Nat} {packet : List UInt8} {q : Request}
    (ok : decode owner packet = some q) : packet.length ≤ 268 := by
  obtain ⟨_,⟨_,hs⟩,rfl⟩ := decode_iff.mp ok
  simp [encode, put]
  omega

/-- An accepted packet cannot be a proper prefix of any accepted packet. -/
theorem no_trailing {owner : Nat} {packet extra : List UInt8} {q : Request}
    (ok : decode owner packet = some q) (nonempty : extra ≠ []) :
    decode owner (packet ++ extra) = none := by
  obtain ⟨_,h,rfl⟩ := decode_iff.mp ok
  have hs : q.code.length < 256^2 := Nat.lt_of_le_of_lt h.2 (by decide)
  have app (w n : Nat) (tail : List UInt8) :
      put w n tail ++ extra = put w n (tail ++ extra) := by
    induction w generalizing n <;> simp_all only [put, List.cons_append]
  simp [decode, encode, app, get_put 8 q.epoch _ h.1, get_put _ _ _ hs, exactSize_iff, nonempty]

end FormLang.Sys.KService.Wire
