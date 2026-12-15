import FormLang.Statistics.Finite
import FormLang.Statistics.Risk

/-! Finite scenarios, not cycle predictions. Each sample supplies the entire
trace or joint outcome. No independence across slots or components is assumed. -/
namespace FormLang.Statistics

namespace ServiceQueue

/-- Arrivals enter before service. Unused capacity expires at slot end. -/
structure Slot where
  arrivals : Nat
  capacity : Nat

def offered (xs : List Slot) := (xs.map Slot.arrivals).sum
def capacity (xs : List Slot) := (xs.map Slot.capacity).sum

def backlog (q : Nat) : List Slot → Nat
  | [] => q
  | s :: xs => backlog (q + s.arrivals - s.capacity) xs

def served (q : Nat) : List Slot → Nat
  | [] => 0
  | s :: xs => min (q + s.arrivals) s.capacity + served (q + s.arrivals - s.capacity) xs

theorem conservation (xs : List Slot) (q : Nat) :
    served q xs + backlog q xs = q + offered xs := by
  induction xs generalizing q with
  | nil => simp [served, backlog, offered]
  | cons s xs ih =>
    specialize ih (q + s.arrivals - s.capacity)
    simp only [served, backlog, offered, List.map_cons, List.sum_cons] at *
    omega

/-- Exact final backlog test. The full interval must also absorb the initial
queue. Every suffix matters because earlier idle capacity cannot be banked. -/
theorem backlog_le_iff (xs : List Slot) (q b : Nat) :
    backlog q xs ≤ b ↔ q + offered xs ≤ capacity xs + b ∧
      ∀ pre post, xs = pre ++ post → offered post ≤ capacity post + b := by
  induction xs generalizing q with
  | nil =>
    simp [backlog, offered, capacity]
  | cons s xs ih =>
    rw [backlog, ih]
    have a : offered (s :: xs) = s.arrivals + offered xs := by simp [offered]
    have c : capacity (s :: xs) = s.capacity + capacity xs := by simp [capacity]
    constructor
    · rintro ⟨h, hs⟩
      refine ⟨by omega, ?_⟩
      rintro (_ | ⟨t, pre⟩) post e
      · simp only [List.nil_append] at e
        subst post
        omega
      · exact hs pre post (List.cons.inj e).2
    · rintro ⟨h, hs⟩
      have rest := hs [s] xs rfl
      exact ⟨by omega, fun pre post e => hs (s :: pre) post (by rw [List.cons_append, ← e])⟩

example : backlog 0 [⟨0, 5⟩, ⟨5, 0⟩] = 5 ∧ backlog 0 [⟨5, 0⟩, ⟨0, 5⟩] = 0 := by
  decide

end ServiceQueue

variable {α : Type}

/-- Two serial hardware costs on the same world, in the same units. Charge
simultaneous overruns only once. Dropping the overlap gives a union budget. -/
theorem Law.serial_tail (d : Law α) (x y : α → Nat) (a b : Nat) (r : Risk)
    (budget : r.den * (d.data.mass (fun w => decide (a < x w)) +
        d.data.mass (fun w => decide (b < y w))) ≤ r.num * d.total +
        r.den * d.data.mass (fun w => decide (a < x w) && decide (b < y w))) :
    d.Tail (fun w => x w + y w) (a + b) r := by
  let E := fun w => decide (a < x w)
  let F := fun w => decide (b < y w)
  have h : d.AtMost (fun w => E w || F w) r := by
    apply Nat.le_of_add_le_add_right
      (b := r.den * d.data.mass (fun w => E w && F w))
    rw [← Nat.left_distrib, mass_union_inter]
    exact budget
  apply Law.weaken h
  intro w hw
  simp [E, F] at hw ⊢
  omega

/-- Identical marginal tails, different sum tails under different couplings. -/
theorem serial_coupling_matters :
    let d : Law Bool := ⟨[(1, true), (1, false)], by decide⟩
    let x := fun w : Bool => if w then 1 else 0
    let y := fun w : Bool => x (!w)
    (d.map x).data.mass (fun n => decide (0 < n)) =
      (d.map y).data.mass (fun n => decide (0 < n)) ∧
    d.Tail (fun w => x w + y w) 1 onePercent ∧
    ¬d.Tail (fun w => x w + x w) 1 onePercent := by decide

namespace Redundancy

/-- Two replicas with a common cause that disables both. Repair time is
measured from the incident, with `none` meaning no recovery. -/
structure Incident where
  shared : Bool
  left : Bool
  right : Bool
  repair : Option Nat

def outage (i : Incident) := i.shared || (i.left && i.right)

def recovered (deadline : Nat) (i : Incident) :=
  i.repair.any fun t => decide (t ≤ deadline)

def down (deadline : Nat) (i : Incident) := outage i && !recovered deadline i

variable (d : Law Incident)

/-- Recovered outages and residual outages partition the original loss. -/
theorem repair_balance (t : Nat) :
    d.data.mass (down t) + d.data.mass (fun i => outage i && recovered t i) =
      d.data.mass outage := by
  have h := mass_union_inter d.data (down t) (fun i => outage i && recovered t i)
  have u : (fun i => down t i || (outage i && recovered t i)) = outage := by
    funext i
    cases e : recovered t i <;> simp [down, e]
  have z : (fun i => down t i && (outage i && recovered t i)) = (fun _ => false) := by
    funext i
    cases e : recovered t i <;> simp [down, e]
  rw [u, z, Dist.mass_false, Nat.add_zero] at h
  exact h.symm

/-- Common causes plus the smaller marginal replica failure mass suffice,
subtracting only repairs known to have restored an actual outage. -/
theorem down_atMost (t : Nat) (r : Risk)
    (budget : r.den * (d.data.mass Incident.shared +
        min (d.data.mass Incident.left) (d.data.mass Incident.right)) ≤
        r.num * d.total + r.den * d.data.mass (fun i => outage i && recovered t i)) :
    d.AtMost (down t) r := by
  let both := fun i : Incident => i.left && i.right
  have joint : d.data.mass both ≤ min (d.data.mass Incident.left) (d.data.mass Incident.right) :=
    Nat.le_min.mpr ⟨Dist.mass_le _ fun _ h => (Bool.and_eq_true _ _ |>.mp h).1,
      Dist.mass_le _ fun _ h => (Bool.and_eq_true _ _ |>.mp h).2⟩
  have union : d.data.mass outage ≤ d.data.mass Incident.shared + d.data.mass both :=
    (mass_union_inter d.data Incident.shared both) ▸ by exact Nat.le_add_right _ _
  have h := Nat.le_trans (Nat.mul_le_mul_left r.den
    (Nat.le_trans union (Nat.add_le_add_left joint _))) budget
  rw [← repair_balance d t, Nat.left_distrib] at h
  exact Nat.le_of_add_le_add_right h

/-- Shared loss alone defeats a product estimate even with perfect local
components. Restoration at the deadline counts as success. -/
theorem shared_fault_regression :
    let d : Law Incident := ⟨[(1, ⟨true, false, false, some 2⟩),
      (99, ⟨false, false, false, none⟩)], by decide⟩
    d.data.mass (down 1) * d.total > d.data.mass (fun i => i.shared || i.left) *
      d.data.mass (fun i => i.shared || i.right) ∧ d.data.mass (down 2) = 0 := by decide

end Redundancy
end FormLang.Statistics
