import FormLang.Architecture.ServicePlatformControl

namespace FormLang.Architecture.ServicePlatformHandlerRun
open BootSerialReturn (S)

def run (step : S → Option S) : Nat → S → Option S
  | 0, s => some s
  | n+1, s => (step s).bind (run step n)

theorem extend {first second : S → Option S} {n s t}
    (incl : ∀ s t, first s = some t → second s = some t)
    (p : run first n s = some t) : run second n s = some t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    rw [run] at p
    cases h : first s with
    | none => rw [h] at p; contradiction
    | some v =>
      rw [h] at p
      rw [run, incl s v h]
      exact ih (s := v) p

variable {step : S → Option S} {n k : Nat} {s t u : S}

private theorem run_add : run step (n+k) s = (run step n s).bind (run step k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, run]; rfl
  | succ n ih =>
    rw [Nat.succ_add, run, run]
    cases step s with
    | none => rfl
    | some v => exact ih (s := v)

theorem trans (a : run step n s = some t) (b : run step k t = some u) :
    run step (n+k) s = some u := by
  rw [run_add, a]
  exact b

theorem split (a : run step n s = some t) (j : Nat) (hj : j ≤ n) :
    ∃ v, run step j s = some v ∧ run step (n-j) v = some t := by
  have h := run_add (step := step) (s := s) (n := j) (k := n-j)
  rw [Nat.add_sub_of_le hj, a] at h
  cases e : run step j s with
  | none => rw [e] at h; contradiction
  | some v => rw [e] at h; exact ⟨v, rfl, h.symm⟩

theorem lift {α : Type} {fetch : Nat → Option (α × Nat)} {act : α → Nat → S → S}
    (p : ServicePlatformControl.Path fetch act s t n)
    (single : ∀ (s : S) op len, fetch s.pc = some (op,len) → step s = some (act op len s)) :
    run step n s = some t := by
  induction p with
  | refl => rfl
  | step f _ ih => rw [run, single _ _ _ f]; exact ih

#print axioms trans
#print axioms split
#print axioms lift
end FormLang.Architecture.ServicePlatformHandlerRun
