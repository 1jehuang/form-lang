/-! Arithmetic model of `measure` in `bootstrap/files.form`. A list models the
scratch stack starting at 50020, in increasing address order. The model uses
natural numbers, not an execution semantics of the host or of the caller. -/
namespace FormLang.Stage2.HostPacking

abbrev Width (width : Nat) : Prop := width = 1 ∨ width = 4 ∨ width = 8

theorem Width.pos {width : Nat} (h : Width width) : 0 < width := by
  unfold Width at h
  omega

/-- Push the successive doubles up to and including `size`. Zero is never
an admitted width. -/
def powers (size q : Nat) : List Nat :=
  if 0 < q ∧ q ≤ size then q :: powers size (q + q) else []
termination_by size + 1 - q
decreasing_by omega

private theorem powers_length (size q n : Nat) (lt : size < q * 2^n) :
    (powers size q).length ≤ n := by
  induction n generalizing q with
  | zero =>
    simp only [Nat.pow_zero, Nat.mul_one] at lt
    rw [powers, ite_eq_right (by omega)]
    exact Nat.le_refl _
  | succ n ih =>
    rw [powers]
    split
    · apply Nat.succ_le_succ
      apply ih
      rw [Nat.pow_succ', ← Nat.mul_assoc, Nat.mul_two] at lt
      exact lt
    · exact Nat.zero_le _

/-- Even at the maximum byte count, the powers occupy at most 24 cells. -/
theorem powers_bound {size width : Nat} (cap : size ≤ 8388608) (hw : Width width) :
    (powers size width).length ≤ 24 := by
  apply powers_length
  have := hw.pos
  omega

structure Registers where
  left : Nat
  count : Nat
  last : Nat

/-- Pop `[p] = q`, shift in a quotient bit, then save `last` iff `q = 8`. -/
private def bit (q : Nat) (r : Registers) : Registers :=
  let shifted := r.count + r.count
  let count := if r.left < q then shifted else shifted + 1
  let left := if r.left < q then r.left else r.left - q
  ⟨left, count, if q = 8 then count else r.last⟩

/-- Folding from the right visits the stack from highest to lowest address. -/
def divide (size width : Nat) : Registers :=
  (powers size width).foldr bit ⟨size, 0, 0⟩

private theorem push {size q : Nat} (h : 0 < q ∧ q ≤ size) :
    divide size q = bit q (divide size (q + q)) := by
  unfold divide
  rw [powers, ite_eq_left h, List.foldr_cons]

private theorem stop {size q : Nat} (h : size < q) :
    divide size q = ⟨size, 0, 0⟩ := by
  unfold divide
  rw [powers, ite_eq_right (by omega), List.foldr_nil]

/-- Before the next pop, the remainder fits below twice the next divisor.
Consequently at most one subtraction is needed. -/
private theorem invariant (size q : Nat) (pos : 0 < q) :
    (divide size q).left + q * (divide size q).count = size ∧
    (divide size q).left < q := by
  by_cases small : size < q
  · rw [stop small]
    exact ⟨by simp, small⟩
  · obtain ⟨eq, lt⟩ := invariant size (q + q) (by omega)
    rw [Nat.add_mul] at eq
    rw [push ⟨pos, by omega⟩]
    simp only [bit]
    split <;> simp only [Nat.mul_add, Nat.mul_one] <;> omega
termination_by size + 1 - q
decreasing_by omega

private theorem quotient (size q : Nat) (pos : 0 < q) :
    size / q = (divide size q).count ∧ size % q = (divide size q).left :=
  (Nat.div_mod_unique pos).mpr (invariant size q pos)

private theorem last_smaller (size q : Nat) (pos : 0 < q) (lt : q < 8)
    (next : (divide size (q + q)).last = size / 8) :
    (divide size q).last = size / 8 := by
  by_cases small : size < q
  · rw [stop small, Nat.div_eq_of_lt (show size < 8 by omega)]
  · rw [push ⟨pos, by omega⟩]
    simpa only [bit, ite_eq_right (Nat.ne_of_lt lt)] using next

private theorem last_exact {width : Nat} (hw : Width width) (size : Nat) :
    (divide size width).last = size / 8 := by
  have eight : (divide size 8).last = size / 8 := by
    rw [(quotient size 8 (by decide)).1]
    by_cases small : size < 8
    · rw [stop small]
    · rw [push ⟨by decide, by omega⟩]; rfl
  have four := last_smaller size 4 (by decide) (by decide) eight
  have two := last_smaller size 2 (by decide) (by decide) four
  rcases hw with rfl | rfl | rfl
  · exact last_smaller size 1 (by decide) (by decide) two
  · exact four
  · exact eight

/-- The division result before checking the remainder, even on partial spans. -/
theorem divide_exact {width : Nat} (hw : Width width) (size : Nat) :
    divide size width = ⟨size % width, size / width, size / 8⟩ := by
  obtain ⟨count, left⟩ := quotient size width hw.pos
  rw [count, left, ← last_exact hw]

structure Span where
  count : Nat
  last : Nat

/-- The caller's byte count (stat size on input) and data window checks.
The starting pointer is checked even for an empty file. -/
def measure (data size width : Nat) : Option Span :=
  if size ≤ 8388608 ∧ Width width ∧ 100000 ≤ data ∧ data < 10000000 then
    let r := divide size width
    if r.left = 0 ∧ data + r.count ≤ 10000000 then some ⟨r.count, r.last⟩ else none
  else none

/-- Exactly the complete, in-window spans pass. `last` is the *inclusive*
index of the zero-initialized final packed word, not a rounded-up length. -/
theorem measure_exact {data size width : Nat} {s : Span} :
    measure data size width = some s ↔
      size ≤ 8388608 ∧ Width width ∧ 100000 ≤ data ∧ data < 10000000 ∧
      data + s.count ≤ 10000000 ∧ size = width * s.count ∧ s.last = size / 8 := by
  unfold measure
  split
  · rename_i h
    simp only [divide_exact h.2.1]
    constructor
    · split
      · rename_i ok
        intro eq
        cases eq
        refine ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, ok.2, ?_, rfl⟩
        simpa only [ok.1, Nat.zero_add] using (Nat.mod_add_div size width).symm
      · intro eq; contradiction
    · rintro ⟨_, hw, _, _, fits, bytes, last⟩
      have eq : size / width = s.count ∧ size % width = 0 :=
        (Nat.div_mod_unique hw.pos).mpr ⟨by rw [Nat.zero_add, ← bytes], hw.pos⟩
      rw [eq.1, eq.2, ite_eq_left ⟨rfl, fits⟩, ← last]
  · rename_i h
    exact iff_of_false (by simp) (fun c => h ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1⟩)

/-- Never drop a partial source cell by rounding the count down. -/
theorem measure_reject_partial {data size width : Nat} (rem : size % width ≠ 0) :
    measure data size width = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro _ ok
  obtain ⟨_, _, _, _, _, whole, _⟩ := measure_exact.mp ok
  exact rem (by rw [whole, Nat.mul_mod_right])

/-- Both the overrun probe and the entire padding word fit in each private
2,000,000-word scratch window. -/
theorem measure_room {data size width : Nat} {s : Span} (ok : measure data size width = some s) :
    size + 1 ≤ 8 * 2000000 ∧ s.last < 2000000 := by
  obtain ⟨cap, _, _, _, _, _, last⟩ := measure_exact.mp ok
  omega

end FormLang.Stage2.HostPacking
