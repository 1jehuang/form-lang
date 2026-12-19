import FormLang.Machine.Running

namespace FormLang.Machine.IOTrace
open Proc Session Spine CutPulse EndToEnd SourceClock

/-- Chronological events, including reset and the indicated source state. -/
def source (f : File) (k : Kernel.Image) (w : World) (n : Nat) : List Ports.Event :=
  Nat.rec (spec f k (sampled f k w) 0).out.events
    (fun r xs => xs ++ (spec f k (sampled f k w) (r+1)).out.events) n

/-- A missing execution anywhere in the inclusive prefix fails the trace. -/
def cpu (f : File) (w : World) (j : Nat) : Option (List Ports.Event) :=
  Nat.rec ((BareCPU.execute f w 0).map fun t => t.out.events)
    (fun r xs => xs.bind fun es =>
      (BareCPU.execute f w (r+1)).map fun t => es ++ t.out.events) j

variable {f : File} {k : Kernel.Image} {w : World} {n j : Nat}

private theorem step (f : File) (w : World) (j : Nat) :
    cpu f w (j+1) = (cpu f w j).bind fun es =>
      (BareCPU.execute f w (j+1)).map fun t => es ++ t.out.events := rfl

theorem quiet (lo : time f k w n ≤ j) (hi : j < time f k w (n+1))
    (ticks : ∀ i ≤ j, Running.Tick f k w i) : cpu f w j = cpu f w (time f k w n) := by
  induction j with
  | zero => rw [Nat.eq_zero_of_le_zero lo]
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le lo with eq | lt
    · rw [eq]
    obtain ⟨t,e,_,gap⟩ := ticks _ (Nat.le_refl _)
    rw [step, e, ih (by omega) (by omega) (fun i h => ticks i (by omega))]
    cases cpu f w (time f k w n) <;> simp [(gap n lt hi).1]

private theorem events {α} (pc : α → Nat) (mem : α → RAM) (s : State α) :
    (observe pc mem s).events = s.out.events := by
  unfold observe
  split <;> rfl

theorem agreement (cuts : ∀ r ≤ n, Running.Cut f k w r)
    (ticks : ∀ j ≤ time f k w n, Running.Tick f k w j) :
    cpu f w (time f k w n) = some (source f k w n) := by
  induction n with
  | zero =>
    obtain ⟨t,e,h,_⟩ := cuts 0 (by omega)
    have ev : t.out.events = (spec f k (sampled f k w) 0).out.events := by
      simpa only [readCPU, readSpec, events] using h.events
    change (BareCPU.execute f w (time f k w 0)).map (fun a => a.out.events) = _
    rw [e, Option.map_some, ev]
    rfl
  | succ n ih =>
    obtain ⟨t,e,h,_⟩ := cuts (n+1) (by omega)
    have ev : t.out.events = (spec f k (sampled f k w) (n+1)).out.events := by
      simpa only [readCPU, readSpec, events] using h.events
    have lt : time f k w n < time f k w (n+1) := strict f k w (Nat.lt_succ_self n)
    have prev := ih (fun r hr => cuts r (by omega)) (fun i hi => ticks i (by omega))
    generalize he : time f k w (n+1) = m at e ⊢
    cases m with
    | zero => omega
    | succ j =>
      have q := quiet (n := n) (j := j) (f := f) (k := k) (w := w)
        (by omega) (by omega) (fun i hi => ticks i (by omega))
      rw [step, q, prev, e]
      simp only [Option.bind_some, Option.map_some, ev]
      rfl

theorem intermediate (cuts : ∀ r ≤ n, Running.Cut f k w r)
    (ticks : ∀ i ≤ j, Running.Tick f k w i)
    (lo : time f k w n < j) (hi : j < time f k w (n+1)) :
    cpu f w j = some (source f k w n) := by
  rw [quiet (Nat.le_of_lt lo) hi ticks]
  exact agreement cuts (fun i h => ticks i (Nat.le_trans h (Nat.le_of_lt lo)))

theorem checked {i : Inputs} (file : Kernel.admit i f = .ok k) (w : World) (n : Nat) :
    let z := Preflight.first f k (sampled f k w) n
    ∀ j ≤ time f k w z.index, ∀ r, time f k w r ≤ j → j < time f k w (r+1) →
      cpu f w j = some (source f k w r) := by
  intro z j bound r lo hi
  obtain ⟨_,cuts,ticks⟩ := Running.checked file w n
  have le : r ≤ z.index := by
    apply Classical.byContradiction
    intro bad
    have := strict f k w (Nat.lt_of_not_ge bad)
    omega
  rw [quiet lo hi (fun i h => ticks i (Nat.le_trans h bound))]
  exact agreement (fun p hp => cuts p (Nat.le_trans hp le)) (fun i h => ticks i (Nat.le_trans (Nat.le_trans h lo) bound))

end FormLang.Machine.IOTrace
