import FormLang.Stage2.NamedScalarCore

/-!
# Byte classes and guarded decimal accumulation in `bootstrap/registers.form`

Use the zero-extended byte codes read by `classify`, not Unicode characters.
The keyword constants are the byte sequences at 5000 through 5024. A name
is represented by its full spelling, not a prefix or hash. This is an
algorithm model, not a proof of the execution of the interning code.
-/
namespace FormLang.Stage2.NamedParse

abbrev Bytes := List Nat

def Initial (c : Nat) : Prop := 65 ≤ c ∧ c ≤ 90 ∨ 97 ≤ c ∧ c ≤ 122 ∨ c = 95
def Digit (c : Nat) : Prop := 48 ≤ c ∧ c ≤ 57
def Part (c : Nat) : Prop := Initial c ∨ Digit c

def Identifier : Bytes → Prop
  | [] => False
  | c :: cs => Initial c ∧ ∀ b ∈ cs, Part b

/-- The non-digit branches to `letter`, in guest test order. -/
def initial (c : Nat) : Bool :=
  if c > 122 then false else if c ≥ 97 then true else if c = 95 then true
  else if c > 90 then false else decide (c ≥ 65)

def digit (c : Nat) : Bool :=
  if c > 57 then false else decide (48 ≤ c)

/-- With `link != 5050` a digit goes to `letter`, not `numeral`. -/
def part (c : Nat) : Bool := initial c || digit c

def identifier : Bytes → Bool
  | [] => false
  | c :: cs => initial c && cs.all part

theorem initial_iff (c : Nat) : initial c = true ↔ Initial c := by
  simp only [initial, Initial, ge_iff_le]
  repeat' split
  all_goals simp <;> omega

theorem digit_iff (c : Nat) : digit c = true ↔ Digit c := by
  simp [digit, Digit]; omega

theorem part_iff (c : Nat) : part c = true ↔ Part c := by
  simp [part, Part, initial_iff, digit_iff]

theorem identifier_iff (xs : Bytes) : identifier xs = true ↔ Identifier xs := by
  cases xs <;> simp [identifier, Identifier, initial_iff, List.all_eq_true, part_iff]

def registers : Bytes := [114,101,103,105,115,116,101,114,115]
def ifKey : Bytes := [105,102]
def gotoKey : Bytes := [103,111,116,111]
def vectors : Bytes := [118,101,99,116,111,114,115]

def Register (xs : Bytes) : Prop :=
  Identifier xs ∧ xs ≠ registers ∧ xs ≠ ifKey ∧ xs ≠ gotoKey

/-- `register_list` excludes just three of the four pre-interned tags. -/
def register (xs : Bytes) : Bool :=
  identifier xs && xs != registers && xs != ifKey && xs != gotoKey

theorem register_iff (xs : Bytes) : register xs = true ↔ Register xs := by
  simp [register, Register, identifier_iff, and_assoc]

theorem vectors_scalar : Register vectors := (register_iff _).mp (by decide)

/-! ## The `digit` and `accumulate` labels -/

def Decimal (xs : Bytes) (v : Nat) : Prop :=
  xs ≠ [] ∧ xs.length ≤ 20 ∧ (∀ c ∈ xs, Digit c) ∧ v < 2^64 ∧
    v = xs.foldl (fun a c => a * 10 + (c - 48)) 0

/-- The guest checks the last possible digit *before* multiplying. -/
def fits (a c : Nat) : Bool :=
  if a < 1844674407370955161 then true
  else if a > 1844674407370955161 then false else decide (c ≤ 53)

def accumulate (a c : Nat) : Nat :=
  let twice := a + a
  let quad := twice + twice
  quad + quad + twice + (c - 48)

theorem accumulate_eq (a c : Nat) : accumulate a c = a * 10 + (c - 48) := by
  dsimp [accumulate]; omega

theorem fits_iff (a c : Nat) (hc : Digit c) :
    fits a c = true ↔ a * 10 + (c - 48) < 2^64 := by
  unfold Digit at hc
  unfold fits
  repeat' split
  all_goals simp <;> omega

/-- None of the addition intermediates wraps, either. -/
theorem accumulate_safe (a c : Nat) (hc : Digit c) (ok : fits a c = true) :
    let twice := a + a
    let quad := twice + twice
    twice < 2^64 ∧ quad < 2^64 ∧ quad + quad < 2^64 ∧ quad + quad + twice < 2^64 ∧
      accumulate a c < 2^64 := by
  rw [fits_iff _ _ hc] at ok
  dsimp only; rw [accumulate_eq]; omega

/-- `used` counts digits already consumed, including leading zeros. -/
def digits (used a : Nat) : Bytes → Option Nat
  | [] => some a
  | c :: cs =>
    if digit c ∧ used < 20 ∧ fits a c then digits (used+1) (accumulate a c) cs
    else none

def decimal : Bytes → Option Nat
  | [] => none
  | c :: cs => digits 0 0 (c :: cs)

private theorem le_fold (xs : Bytes) (a : Nat) :
    a ≤ xs.foldl (fun v c => v * 10 + (c - 48)) a := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl _
  | cons c cs ih => exact Nat.le_trans (by omega) (ih (a * 10 + (c - 48)))

private theorem digits_iff (xs : Bytes) (used a v : Nat) (count : used ≤ 20) (bound : a < 2^64) :
    digits used a xs = some v ↔ used + xs.length ≤ 20 ∧ (∀ c ∈ xs, Digit c) ∧
      v < 2^64 ∧ v = xs.foldl (fun n c => n * 10 + (c - 48)) a := by
  induction xs generalizing used a with
  | nil => simp [digits, count, eq_comm]; omega
  | cons c cs ih =>
    rw [digits, List.length_cons, List.forall_mem_cons, List.foldl_cons]
    simp only [accumulate_eq]
    constructor
    · intro ok
      split at ok
      · rename_i h
        obtain ⟨hd', hu, hf⟩ := h
        have hd := (digit_iff c).mp hd'
        obtain ⟨len, tail, val, eq⟩ := (ih _ _ hu ((fits_iff _ _ hd).mp hf)).mp ok
        exact ⟨by omega, ⟨hd, tail⟩, val, eq⟩
      · contradiction
    · rintro ⟨len, ⟨hd, tail⟩, val, rfl⟩
      have small := Nat.lt_of_le_of_lt (le_fold cs (a * 10 + (c - 48))) val
      have step : used < 20 := by omega
      rw [ite_eq_left ⟨(digit_iff c).mpr hd, step, (fits_iff _ _ hd).mpr small⟩]
      exact (ih _ _ step small).mpr ⟨by omega, tail, val, rfl⟩

/-- Exact decimal acceptance, not merely soundness on canonical spellings. -/
theorem decimal_iff (xs : Bytes) (v : Nat) : decimal xs = some v ↔ Decimal xs v := by
  cases xs with
  | nil => simp [decimal, Decimal]
  | cons c cs =>
    rw [decimal, digits_iff _ _ _ _ (by decide) (by decide)]
    simp [Decimal]

theorem decimal_reject (xs : Bytes) : decimal xs = none ↔ ¬ ∃ v, Decimal xs v := by
  simp [Option.eq_none_iff_forall_ne_some, decimal_iff]

end FormLang.Stage2.NamedParse
