import FormLang.Machine.Platform

namespace FormLang.Machine.CallMiss
open Proc Access Supervisor Session

/-- Empty intervals cannot conflict before the end of the request. -/
private def distance (p : Span) (l hi : Nat) : Nat :=
  let h := min hi (2^64)
  let b := p.base.toNat
  if h ≤ l then p.count else if b < l then l - b else if b < h then 0 else 2^64 - b + l

private def offset (f : File) (p : Span) : Nat :=
  min (min (min (distance p p.lo p.hi) (distance p 0x100000 (text f).limit))
    (distance p 0x122000 0x122040)) (distance p 0x123000 0x123280)

/-- First protected byte offset, retaining the full natural request length. -/
def first (f : File) (p : Span) : Option Nat :=
  let j := offset f p
  if j < p.count then some j else none

private theorem rangeBound {p : Span} {n l h : Nat} (hn : n ≤ p.count) :
    n ≤ distance p l h ↔ Window.excludes p.base n l h = true := by
  simp only [distance, Window.excludes, Window.disjoint, decide_eq_true_eq]
  split <;> simp_all <;> omega

private theorem prefixBound {f : File} {p : Span} {n : Nat} (hn : n ≤ p.count) :
    n ≤ offset f p ↔ Window.clear f p.lo p.hi p.base n = true := by
  simp only [offset, Nat.le_min, rangeBound hn, Window.clear, Bool.and_eq_true]

theorem absent {f p} : first f p = none ↔ safe f (some p) = true := by
  rw [safe, ← prefixBound (p := p) (Nat.le_refl _)]
  simp [first]

theorem earliest {f p j} (e : first f p = some j) :
    j < p.count ∧ Window.area f p.lo p.hi (p.base + UInt64.ofNat j) ∧
    ∀ a, a < j → ¬Window.area f p.lo p.hi (p.base + UInt64.ofNat a) := by
  simp only [first] at e
  split at e
  · next hj =>
      cases Option.some.inj e
      have before := Window.clear_iff.mp ((prefixBound (f := f) (p := p) (Nat.le_of_lt hj)).mp (Nat.le_refl _))
      refine ⟨hj, ?_, fun a ha hit => before _ hit a ha rfl⟩
      apply Classical.byContradiction
      intro miss
      apply Nat.not_succ_le_self (offset f p)
      apply (prefixBound (p := p) (n := offset f p + 1) hj).mpr
      apply Window.clear_iff.mpr
      intro x hit a ha eq
      subst x
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ha) with lt | rfl
      · exact before _ hit a lt rfl
      · exact miss hit
  · contradiction

end FormLang.Machine.CallMiss
