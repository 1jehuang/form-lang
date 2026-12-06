import Std

namespace FormLang.VectorSumRace

/-- Lanes are listed in update order, with the next lane first. -/
structure Lanes where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64

/-- Add to the first lane, then rotate it to the back of the queue. -/
def step (s : Lanes) (x : UInt64) : Lanes := ⟨s.b, s.c, s.d, s.a + x⟩

def horizontal (s : Lanes) : UInt64 := (s.a + s.b) + (s.c + s.d)

theorem horizontal_step (s : Lanes) (x : UInt64) :
    horizontal (step s x) = horizontal s + x := by
  simp only [horizontal, step]
  ac_rfl

/-- The invariant holds after any prefix, including a partial group of four. -/
theorem horizontal_fold (xs : List UInt64) (s : Lanes) :
    horizontal (xs.foldl step s) = xs.foldl (· + ·) (horizontal s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih, horizontal_step]

/-- Algorithm correctness for wrapping words, not a certificate for machine code. -/
theorem vector_sum_eq_scalar (xs : List UInt64) :
    horizontal (xs.foldl step ⟨0, 0, 0, 0⟩) = xs.foldl (· + ·) 0 :=
  horizontal_fold xs _

end FormLang.VectorSumRace
