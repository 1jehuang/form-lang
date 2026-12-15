import FormLang.Statistics.Finite

/-! Finite-support Markov transitions. Each step multiplies raw counts by the
common row denominator, so no path needs rounding or resampling. -/
namespace FormLang.Statistics

structure Kernel (α : Type) where
  den : Nat
  positive : 0 < den
  row : α → Dist α
  balanced : ∀ x, (row x).mass (fun _ => true) = den

namespace Kernel
variable {α : Type} (k : Kernel α)

/-- Unnormalized integral of a natural-valued observation. -/
def observe (d : Dist α) (f : α → Nat) : Nat :=
  d.foldr (fun x s => x.1 * f x.2 + s) 0

theorem indicator (d : Dist α) (e : α → Bool) :
    observe d (fun x => if e x then 1 else 0) = d.mass e := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    cases h : e x.2 <;> simp [observe, Dist.mass, h] at ih ⊢ <;> exact ih

def advance (d : Dist α) : Dist α :=
  d.flatMap fun x => (k.row x.2).map fun y => (x.1 * y.1, y.2)

private theorem scaled_append (a b : Dist α) (w : Nat) (f : α → Nat) :
    observe ((a.map fun x => (w * x.1, x.2)) ++ b) f =
      w * observe a f + observe b f := by
  induction a with
  | nil => simp [observe]
  | cons x a ih =>
    simp only [List.map, List.cons_append, observe, List.foldr] at ih ⊢
    rw [ih, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

theorem propagation (d : Dist α) (f : α → Nat) :
    observe (k.advance d) f = observe d (fun x => observe (k.row x) f) := by
  induction d with
  | nil => rfl
  | cons x d ih =>
    unfold advance at *
    rw [List.flatMap_cons, scaled_append, ih]
    rfl

theorem event (d : Dist α) (e : α → Bool) :
    (k.advance d).mass e = observe d (fun x => (k.row x).mass e) := by
  simp only [← indicator, propagation]

theorem mass (d : Dist α) :
    (k.advance d).mass (fun _ => true) = d.mass (fun _ => true) * k.den := by
  simp only [event, k.balanced]
  induction d with
  | nil => simp [observe, Dist.mass]
  | cons x d ih =>
    simp only [observe, Dist.mass, List.foldr, List.map, ite_true, Nat.add_mul] at ih ⊢
    rw [ih]

def step (d : Law α) : Law α where
  data := k.advance d.data
  positive := by rw [mass]; exact Nat.mul_pos d.positive k.positive

def run (d : Law α) : Nat → Law α
  | 0 => d
  | n + 1 => k.step (run d n)

theorem run_total (d : Law α) (n : Nat) :
    (k.run d n).total = d.total * k.den ^ n := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run, Nat.pow_succ, ← Nat.mul_assoc, ← ih]
    exact k.mass _

theorem propagate (d : Law α) (f : α → Nat) :
    observe (k.step d).data f = observe d.data (fun x => observe (k.row x) f) :=
  k.propagation d.data f

theorem step_event (d : Law α) (e : α → Bool) :
    (k.step d).data.mass e = observe d.data (fun x => (k.row x).mass e) := by
  rw [← indicator, propagate]
  simp only [indicator]

/-- Invariance in the weak form, testing every natural-valued observable. -/
def Stationary (d : Law α) := ∀ f : α → Nat,
  observe (k.step d).data f = observe d.data f * k.den

theorem stationary_run (d : Law α) (h : k.Stationary d) (n : Nat) (f : α → Nat) :
    observe (k.run d n).data f = observe d.data f * k.den ^ n := by
  induction n generalizing f with
  | zero => simp [run]
  | succ n ih =>
    rw [run, propagate, ih, ← propagate, h, Nat.mul_assoc, Nat.mul_comm k.den,
      Nat.pow_succ]

theorem stationary_event (d : Law α) (h : k.Stationary d) (n : Nat) (e : α → Bool) :
    (k.run d n).data.mass e = d.data.mass e * k.den ^ n := by
  rw [← indicator, stationary_run _ _ h, indicator]

/-- A stationary bit that keeps its value with probability 3/4. -/
def sticky : Kernel Bool where
  den := 4
  positive := by decide
  row x := [(3,x),(1,!x)]
  balanced _ := rfl

def fair : Law Bool := ⟨[(1,false),(1,true)], by decide⟩

theorem sticky_stationary : sticky.Stationary fair := by
  intro f
  rw [propagate]
  simp [observe, sticky, fair]
  omega

def stickyJoint : Law (Bool × Bool) :=
  ⟨fair.data.flatMap (fun x => (sticky.row x.2).map fun y => (x.1 * y.1, x.2, y.2)), by decide⟩

/-- Despite stationary fair marginals, conditioning on the current bit being
 true raises the next-bit probability from 1/2 to 3/4. -/
theorem sticky_dependence :
    (sticky.step fair).AtMost id ⟨1,2,by decide,by decide⟩ ∧
    ¬ (stickyJoint.given Prod.fst (by decide)).AtMost Prod.snd
      ⟨1,2,by decide,by decide⟩ := by decide

end Kernel
end FormLang.Statistics
