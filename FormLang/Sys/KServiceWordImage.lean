import FormLang.Sys.KServiceABI

/-! Canonical retained control bytes. This specifies the image, not atomic
writes, persistence across reset, or integrity of the retained state. -/
namespace FormLang.Sys.KServiceWordImage
open KServiceABI (Words)

private def put : Nat → Nat → List UInt8 → List UInt8
  | 0, _, tail => tail
  | width+1, n, tail => UInt8.ofNat n :: put width (n / 256) tail

private theorem put_length (width n : Nat) (tail : List UInt8) :
    (put width n tail).length = tail.length + width := by
  induction width generalizing n <;> simp [put, *, Nat.add_assoc]

/-- Eight little-endian u64s. The final word is 0 for false and 1 for true. -/
def encode (w : Words) : List UInt8 :=
  put 8 w.slots.toNat <| put 8 w.aSlots.toNat <| put 8 w.bSlots.toNat <|
  put 8 w.aEpoch.toNat <| put 8 w.aFuel.toNat <|
  put 8 w.bEpoch.toNat <| put 8 w.bFuel.toNat <| put 8 w.turn.toNat []

@[simp] theorem encode_length (w : Words) : (encode w).length = 64 := by
  simp [encode, put_length]

-- Only construct a candidate here. The exact image check below rejects
-- truncated words, trailing bytes, and turns other than 0 or 1.
private def get : Nat → List UInt8 → Nat × List UInt8
  | 0, bytes => (0, bytes)
  | _+1, [] => (0, [])
  | width+1, b::bs =>
    let (n, tail) := get width bs
    (b.toNat + 256 * n, tail)

private theorem get_put (width n : Nat) (tail : List UInt8) (h : n < 256^width) :
    get width (put width n tail) = (n, tail) := by
  induction width generalizing n with
  | zero => simp at h; simp [put, get, h]
  | succ width ih =>
    rw [Nat.pow_succ] at h
    rw [put, get, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)]
    simp [Nat.mod_add_div]

private theorem get_word (n : UInt64) (tail : List UInt8) :
    get 8 (put 8 n.toNat tail) = (n.toNat, tail) :=
  get_put _ _ _ n.toNat_lt_size

private def candidate (bytes : List UInt8) : Words :=
  let (slots, bs) := get 8 bytes
  let (aSlots, bs) := get 8 bs
  let (bSlots, bs) := get 8 bs
  let (aEpoch, bs) := get 8 bs
  let (aFuel, bs) := get 8 bs
  let (bEpoch, bs) := get 8 bs
  let (bFuel, bs) := get 8 bs
  let (turn, _) := get 8 bs
  ⟨.ofNat slots, .ofNat aSlots, .ofNat bSlots, .ofNat aEpoch, .ofNat aFuel,
    .ofNat bEpoch, .ofNat bFuel, turn == 1⟩

private theorem candidate_encode (w : Words) : candidate (encode w) = w := by
  have ht : w.turn.toNat < 256^8 := by cases w.turn <;> decide
  have turn : (w.turn.toNat == 1) = w.turn := by cases w.turn <;> rfl
  simp [candidate, encode, get_word, get_put _ _ _ ht, turn]

def decode (bytes : List UInt8) : Option Words :=
  let w := candidate bytes
  if encode w = bytes then some w else none

@[simp] theorem roundtrip (w : Words) : decode (encode w) = some w := by
  simp [decode, candidate_encode]

theorem canonical {bytes w} : decode bytes = some w ↔ encode w = bytes := by
  constructor
  · simp only [decode]
    split
    · intro h; cases h; assumption
    · simp
  · rintro rfl; exact roundtrip _

theorem injective {w v} (h : encode w = encode v) : w = v := by
  simpa using congrArg decode h

end FormLang.Sys.KServiceWordImage
