import Std

/-! IEEE 754-2019 binary64 interchange encoding (§3.4), in architectural
bit order (no byte serialization). `flipSign` projects one 64-bit lane of
Intel SDM Vol. 2D `XORPD` with a sign-bit-only mask, assuming a legal,
normally completing instruction. No rounded arithmetic, MXCSR, timing or
other register effects are modeled. -/
namespace FormLang.Hardware.Binary64

abbrev Word := BitVec 64
def sign (w : Word) := w.msb
def exponent (w : Word) := w.extractLsb' 52 11
def fraction (w : Word) := w.extractLsb' 0 52

inductive Class where
  | zero | subnormal | normal | infinity | nan
  deriving Repr, DecidableEq

def classify (w : Word) : Class :=
  if exponent w = 0 then (if fraction w = 0 then .zero else .subnormal)
  else if exponent w = 2047 then (if fraction w = 0 then .infinity else .nan)
  else .normal

/-- Exact value `(-1)^negative * significand * 2^power`, retaining zero's sign. -/
structure Dyadic where
  negative : Bool
  significand : Nat
  power : Int
  deriving Repr, DecidableEq

def finiteValue (w : Word) : Option Dyadic :=
  if exponent w = 2047 then none
  else if exponent w = 0 then some ⟨sign w, (fraction w).toNat, -1074⟩
  else some ⟨sign w, 2^52 + (fraction w).toNat, Int.ofNat (exponent w).toNat - 1075⟩

theorem nonfinite_iff (w : Word) : finiteValue w = none ↔
    classify w = .infinity ∨ classify w = .nan := by
  by_cases h : exponent w = 2047 <;> by_cases z : exponent w = 0 <;>
    by_cases f : fraction w = 0 <;> simp_all [finiteValue, classify]

def flipSign (w : Word) : Word := w ^^^ 0x8000000000000000

@[simp] theorem flip_sign (w : Word) : sign (flipSign w) = !(sign w) := by
  unfold sign flipSign; bv_decide
@[simp] theorem flip_exponent (w : Word) : exponent (flipSign w) = exponent w := by
  unfold exponent flipSign; bv_decide
@[simp] theorem flip_fraction (w : Word) : fraction (flipSign w) = fraction w := by
  unfold fraction flipSign; bv_decide
@[simp] theorem flip_twice (w : Word) : flipSign (flipSign w) = w := by
  unfold flipSign; bv_decide
@[simp] theorem flip_class (w : Word) : classify (flipSign w) = classify w := by
  simp [classify]
theorem flip_finite (w : Word) : finiteValue (flipSign w) =
    (finiteValue w).map (fun d => {d with negative := !d.negative}) := by
    by_cases h : exponent w = 2047 <;> by_cases z : exponent w = 0 <;>
      simp only [finiteValue, flip_exponent, flip_fraction, flip_sign, h, z, ite_true, ite_false] <;> rfl

example : finiteValue 0 = some ⟨false, 0, -1074⟩ ∧
    finiteValue 0x8000000000000000 = some ⟨true, 0, -1074⟩ := by decide
example : classify 1 = .subnormal ∧ finiteValue 1 = some ⟨false, 1, -1074⟩ := by decide
example : classify 0x0010000000000000 = .normal ∧
    finiteValue 0x0010000000000000 = some ⟨false, 2^52, -1074⟩ := by decide
example : classify 0xfff0000000000000 = .infinity ∧
    classify 0x7ff0000000000001 = .nan ∧ classify 0x7ff8000000000001 = .nan := by decide

end FormLang.Hardware.Binary64
