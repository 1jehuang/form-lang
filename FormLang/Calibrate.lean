import FormLang.Refine

/-!
# Calibrated time and energy

Proven counts become time (or energy) on a specific machine by weighting each
resource with a measured per-machine unit cost. The weights are the only
calibrated input, and they enter as data, not as assumptions about the program.
Because weighting is linear and monotone, all exact cost theorems carry over:
compiled programs take exactly the time the model says, and improvements never
add time.
-/

namespace FormLang
variable {R : Type}

/-- Measured unit costs for a finite resource list (e.g. ns per cache miss). -/
structure Calib (R : Type) where
  resources : List R
  unit : R → Nat

def timeL (u : R → Nat) (c : Cost R) : List R → Nat
  | [] => 0
  | r :: rs => u r * c.get r + timeL u c rs

def Calib.time (κ : Calib R) (c : Cost R) : Nat := timeL κ.unit c κ.resources

theorem timeL_add (u : R → Nat) (a b : Cost R) :
    ∀ l, timeL u (a + b) l = timeL u a l + timeL u b l
  | [] => rfl
  | r :: rs => by
    simp only [timeL, Cost.add_get, Nat.mul_add, timeL_add u a b rs]; omega

theorem timeL_mono (u : R → Nat) {a b : Cost R} (h : a ≤ b) :
    ∀ l, timeL u a l ≤ timeL u b l
  | [] => Nat.le_refl _
  | r :: rs => Nat.add_le_add (Nat.mul_le_mul_left _ (h r)) (timeL_mono u h rs)

theorem Calib.time_add (κ : Calib R) (a b : Cost R) :
    κ.time (a + b) = κ.time a + κ.time b := timeL_add _ _ _ _

theorem Calib.time_mono (κ : Calib R) {a b : Cost R} (h : a ≤ b) : κ.time a ≤ κ.time b :=
  timeL_mono _ h _

/-- Time on the machine of a compiled program equals the model's time. -/
theorem Impl.time_compile {I L : Iface R} (A : Impl I L) (κ : Calib R)
    (P : Prog I.Op I.St) (t : L.St) :
    κ.time (cost L (A.compile P) t) = κ.time (cost I P (A.abs t)) := by
  rw [A.cost_compile]

end FormLang
