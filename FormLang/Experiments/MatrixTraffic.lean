import FormLang.Experiments.MatrixWidth
import FormLang.Experiments.MatrixReads

namespace FormLang.MatrixTraffic
open MatrixReads

abbrev Addr := Address shape72
abbrev Request := Input shape72

/-- A trace may depend on the request. The initial footprint includes any
input-dependent information available before paid observations. A footprint
counts source coordinates, not the number of bits in a derived summary. -/
structure Trace where
  initial : List Addr
  paid : List (List Addr)

def Trace.cover (t : Trace) := t.initial ++ t.paid.flatten

/-- Agreement on the original coordinates charged on this run must suffice to
reproduce the answer. No obligation to reproduce intermediate states. -/
def Accounted (answer : Request → Nat) (trace : Request → Trace) :=
  ∀ x, Determines answer x (· ∈ (trace x).cover)

def zero : Request := fun _ => 0

theorem traffic (answer : Request → Nat) (trace : Request → Trace)
    (ok : ∀ x, answer x = checksum x) (acc : Accounted answer trace) :
    9687 ≤ (trace zero).initial.length + ((trace zero).paid.map List.length).sum := by
  have h := (certificate72 answer id ok).1 (trace zero).cover (acc zero)
  simpa only [Trace.cover, List.length_append, List.length_flatten] using h

private theorem capacity (groups : List (List Addr)) (w : Nat)
    (h : ∀ g ∈ groups, g.length ≤ w) :
    (groups.map List.length).sum ≤ groups.length * w := by
  induction groups with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := ih ht
    omega

/-- Width and initial knowledge are parameters, not hardware facts. -/
theorem budget (answer : Request → Nat) (trace : Request → Trace)
    (ok : ∀ x, answer x = checksum x) (acc : Accounted answer trace)
    (p w : Nat) (prior : (trace zero).initial.length ≤ p)
    (width : ∀ g ∈ (trace zero).paid, g.length ≤ w) :
    9687 ≤ p + (trace zero).paid.length * w :=
  Nat.le_trans (traffic answer trace ok acc) (Nat.add_le_add prior (capacity _ _ width))

/-- Omitting the accounting obligation admits an exact answer with an empty log. -/
theorem unaccounted : ∃ trace : Request → Trace,
    (∀ x, (trace x).initial = [] ∧ (trace x).paid = []) ∧ ¬ Accounted checksum trace := by
  refine ⟨fun _ => ⟨[],[]⟩,fun _ => ⟨rfl,rfl⟩,fun acc => ?_⟩
  have := traffic checksum _ (fun _ => rfl) acc
  change 9687 ≤ 0 at this
  omega

/-- A trace with these budgets exists exactly when the capacities cover the
input. This allows overlap and adaptive selection on the lower-bound side. -/
theorem feasible (answer : Request → Nat) (ok : ∀ x, answer x = checksum x) (p w k : Nat) :
    (∃ trace : Request → Trace, Accounted answer trace ∧ ∀ x,
      (trace x).initial.length ≤ p ∧ (trace x).paid.length ≤ k ∧
      ∀ g ∈ (trace x).paid, g.length ≤ w) ↔ 9687 ≤ p + k*w := by
  constructor
  · rintro ⟨trace,acc,h⟩
    obtain ⟨prior,count,width⟩ := h zero
    exact Nat.le_trans (budget answer trace ok acc p w prior width)
      (Nat.add_le_add_left (Nat.mul_le_mul_right w count) _)
  · intro room
    obtain ⟨s,size,cert⟩ := (certificate72 answer id ok).2
    have fits : (s.drop p).length ≤ k*w := by rw [List.length_drop]; omega
    obtain ⟨⟨flat,width⟩,count⟩ := MatrixWidth.fill_spec (s.drop p) fits
    refine ⟨fun _ => ⟨s.take p, MatrixWidth.fill w k (s.drop p)⟩,?_, fun _ =>
      ⟨by change (s.take p).length ≤ p; rw [List.length_take]; exact Nat.min_le_left _ _, Nat.le_of_eq count, width⟩⟩
    intro x
    change Determines answer x (fun a => a ∈ s.take p ++ (MatrixWidth.fill w k (s.drop p)).flatten)
    rw [flat,List.take_append_drop]
    exact cert x

/-- Exact assumption frontier for a 303-observation lower bound. -/
theorem floor303 (answer : Request → Nat) (ok : ∀ x, answer x = checksum x) (p w : Nat) :
    (¬ ∃ trace : Request → Trace, Accounted answer trace ∧ ∀ x,
      (trace x).initial.length ≤ p ∧ (trace x).paid.length ≤ 302 ∧
      ∀ g ∈ (trace x).paid, g.length ≤ w) ↔ p + 302*w < 9687 := by
  rw [feasible answer ok, Nat.not_le]

theorem max_prior32 (p : Nat) : p + 302*32 < 9687 ↔ p ≤ 22 := by omega

end FormLang.MatrixTraffic
