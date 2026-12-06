import Std

/-! Integer picosecond prediction intervals. A finite check certifies only the
supplied observations, not future timings or the accuracy of a hardware clock. -/
namespace FormLang.Experiments.TimingError

structure Interval where
  lowerPs : Int
  upperPs : Int
  deriving DecidableEq, Repr

def Interval.Contains (i : Interval) (timePs : Int) : Prop :=
  i.lowerPs ≤ timePs ∧ timePs ≤ i.upperPs

/-- Strict separation, unlike merely touching endpoints, implies strict order. -/
theorem ordered_of_separated {a b : Interval} {x y : Int}
    (hx : a.Contains x) (hy : b.Contains y) (gap : a.upperPs < b.lowerPs) : x < y :=
  Int.lt_of_le_of_lt hx.2 (Int.lt_of_lt_of_le gap hy.1)

structure Sample where
  prediction : Interval
  observedPs : Int
  deriving DecidableEq, Repr

def checkBounds (samples : List Sample) : Bool :=
  samples.all fun s => decide (s.prediction.lowerPs ≤ s.observedPs ∧
    s.observedPs ≤ s.prediction.upperPs)

/-- Checking a finite table is equivalent to containment for every row. -/
theorem checkBounds_iff (samples : List Sample) : checkBounds samples = true ↔
    ∀ s ∈ samples, s.prediction.Contains s.observedPs := by
  simp [checkBounds, List.all_eq_true, Interval.Contains]

theorem ordered_of_checked {samples : List Sample} (ok : checkBounds samples = true)
    {a b : Sample} (ha : a ∈ samples) (hb : b ∈ samples)
    (gap : a.prediction.upperPs < b.prediction.lowerPs) : a.observedPs < b.observedPs :=
  ordered_of_separated ((checkBounds_iff samples).mp ok a ha)
    ((checkBounds_iff samples).mp ok b hb) gap

end FormLang.Experiments.TimingError
