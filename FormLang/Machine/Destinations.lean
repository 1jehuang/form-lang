import FormLang.Machine.Access

namespace FormLang.Machine.Destinations
open Proc Access

/-- Requested half-open extent, without mapping or permission claims. -/
def Within (p : Span) (l r : Nat) : Prop :=
  l ≤ p.base.toNat ∧ p.base.toNat + p.count ≤ r

/-- Low data also needs stack separation when no stack floor is known. -/
def Region (p : Span) : Prop :=
  p.count = 0 ∨
    ((Within p 0x122040 0x123000 ∨ Within p 0x123280 (2^64)) ∧
      (p.lo = p.hi ∨ p.base.toNat + p.count ≤ p.lo ∨ p.hi ≤ p.base.toNat ∨
       0x16d000 ≤ p.base.toNat))

theorem separated {f : File} (elf : BootElf.accept f = true) {p : Span}
    (hi : p.hi ≤ 0x16d000) (h : Region p) :
    Access.safe f (some p) = true := by
  have textEnd : (text f).limit ≤ 0x121000 := by
    have := (BootElf.checked elf).2.2.2.1
    change 0x100000 + BootElf.textSize f ≤ 0x121000
    omega
  rw [Access.safe, Window.clear_iff]
  intro a zone j short eq
  subst a
  simp only [Region, Within] at h
  have bound : p.base.toNat + j < 2^64 := by omega
  simp only [Window.area, Guard.desc, UInt64.toNat_add, UInt64.toNat_ofNat',
    Nat.add_mod_mod, Nat.mod_eq_of_lt bound] at zone
  omega

variable {p : Span}

theorem postStack (h : Within p 0x16d000 (2^64)) : Region p := by
  simp only [Region, Within] at *
  omega

theorem direct {pa : Word} (base : p.base = 0xffff800000000000 + pa)
    (size : pa.toNat + p.count ≤ 2^47) : Region p := by
  by_cases empty : p.count = 0
  · exact .inl empty
  apply postStack
  unfold Within
  rw [base, UInt64.toNat_add]
  change 0x16d000 ≤ (0xffff800000000000 + pa.toNat) % 2^64 ∧
    (0xffff800000000000 + pa.toNat) % 2^64 + p.count ≤ 2^64
  omega

theorem globals (floor : 0x12d000 ≤ p.lo)
    (h : Within p 0x122040 0x123000 ∨ Within p 0x123280 0x12d000) : Region p := by
  simp only [Region, Within] at *
  omega

theorem scratch (h : Within p 0x12d000 p.lo) (top : p.lo ≤ 0x16d000) : Region p := by
  simp only [Region, Within] at *
  omega

theorem trap (h : Within p 0x16cf50 0x16d000)
    (top : p.hi ≤ 0x16cf50 ∨ p.lo = p.hi) : Region p := by
  simp only [Region, Within] at *
  omega

/-- At startup with no live ancestors, the descriptor gaps suffice. -/
theorem startup {f : File} (elf : BootElf.accept f = true)
    (empty : p.lo = p.hi) (top : p.hi ≤ 0x16d000)
    (data : Within p 0x122040 0x123000 ∨ Within p 0x123280 (2^64)) :
    Access.safe f (some p) = true :=
  separated elf top (.inr ⟨data, .inl empty⟩)

end FormLang.Machine.Destinations
