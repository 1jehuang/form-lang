import FormLang.Architecture.ServiceResidentPrice
import FormLang.Sys.KDistance

namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys

/-- A nonwrapping increment costs 17 instructions more than a NOP. -/
theorem bit_meter (a : Nat) (bits : List Bool) (fit : a + bits.length < 256) :
    Guest.meter a (KBitset.encode bits) = 21 * bits.length + 17 * bits.count true := by
  induction bits generalizing a with
  | nil => rfl
  | cons b bits ih =>
    rw [List.length_cons] at fit
    have h : a ≠ 255 := by omega
    cases b with
    | false =>
      have tail := ih a (by omega)
      simp [KBitset.encode, Guest.meter] at tail ⊢
      omega
    | true =>
      have tail := ih (a+1) (by omega)
      simp [KBitset.encode, Guest.meter, h] at tail ⊢
      omega

/-- Only the service slices counted by `price`, not scheduler or elapsed time. -/
def bitPrice (length ones : Nat) : Nat :=
  ServiceResidentStage.cost length + (25 + 21 * length + 17 * ones) + 4126

theorem bit_price (i epoch : Nat) (bits : List Bool) (fit : bits.length < 256) :
    price (KBitset.request i epoch bits) = bitPrice bits.length (bits.count true) := by
  change ServiceResidentStage.cost (KBitset.encode bits).length +
    (25 + Guest.meter 0 (KBitset.encode bits)) + 4126 = _
  rw [bit_meter 0 bits (by simpa using fit),
    show (KBitset.encode bits).length = bits.length by simp [KBitset.encode],
    ← Nat.add_assoc 25]
  rfl

theorem distance_price (i epoch : Nat) (j : KDistance.Job) :
    price (KDistance.request i epoch j) = bitPrice (8 * j.left.length) (KDistance.distance j) := by
  have fit : (KDistance.bits j).length < 256 := by
    rw [KDistance.cost]
    have := j.bound
    omega
  rw [KDistance.request, bit_price i epoch _ fit, KDistance.cost, KDistance.mismatches]

#print axioms bit_price
#print axioms distance_price
end FormLang.Architecture.ServiceResident
