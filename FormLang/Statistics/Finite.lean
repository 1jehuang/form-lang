import FormLang.Tail

/-! Finite laws for exact statistical claims. A weight is a relative count,
not a percentage. Empty and all-zero workloads cannot certify a percentile. -/
namespace FormLang.Statistics

variable {α β : Type}

structure Law (α : Type) where
  data : Dist α
  positive : 0 < data.mass (fun _ => true)

/-- Rational error probability in [0,1], without rounding. -/
structure Risk where
  num : Nat
  den : Nat
  positive : 0 < den
  bounded : num ≤ den

def onePercent : Risk := ⟨1,100,by decide,by decide⟩

namespace Law

def total (d : Law α) := d.data.mass (fun _ => true)

def AtMost (d : Law α) (e : α → Bool) (r : Risk) :=
  r.den * d.data.mass e ≤ r.num * d.total

instance (d : Law α) (e : α → Bool) (r : Risk) : Decidable (d.AtMost e r) := by
  unfold AtMost; infer_instance

def probability (d : Law α) (e : α → Bool) : Risk :=
  ⟨d.data.mass e,d.total,d.positive,Dist.mass_le d.data (fun _ _ => rfl)⟩

theorem weaken {d : Law α} {e f : α → Bool} {r : Risk}
    (h : d.AtMost f r) (sub : ∀ x, e x → f x) : d.AtMost e r :=
  Nat.le_trans (Nat.mul_le_mul_left _ (Dist.mass_le _ sub)) h

private theorem map_mass (xs : Dist α) (f : α → β) (e : β → Bool) :
    Dist.mass (xs.map fun x => (x.1,f x.2)) e = xs.mass (e ∘ f) := by
  simp [Dist.mass,List.map_map,Function.comp_def]

/-- Law of a random variable, preserving repeated observations and ties. -/
def map (d : Law α) (f : α → β) : Law β where
  data := d.data.map fun x => (x.1,f x.2)
  positive := by rw [map_mass]; exact d.positive

@[simp] theorem map_event (d : Law α) (f : α → β) (e : β → Bool) :
    (d.map f).data.mass e = d.data.mass (e ∘ f) := map_mass _ _ _

@[simp] theorem map_total (d : Law α) (f : α → β) : (d.map f).total = d.total :=
  map_mass _ _ _

theorem map_iff (d : Law α) (f : α → β) (e : β → Bool) (r : Risk) :
    (d.map f).AtMost e r ↔ d.AtMost (e ∘ f) r := by simp [AtMost]

def joint (d : Law α) (x : α → β) (y : α → γ) := d.map fun a => (x a,y a)

private theorem filter_mass (xs : Dist α) (e f : α → Bool) :
    Dist.mass (xs.filter fun x => e x.2) f = xs.mass (fun x => e x && f x) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : e a.2 <;> simp [List.filter,h,Dist.mass] at ih ⊢ <;> exact ih

/-- Conditioning on a null event is not a defined operation. -/
def given (d : Law α) (e : α → Bool) (h : 0 < d.data.mass e) : Law α where
  data := d.data.filter fun x => e x.2
  positive := by rw [filter_mass]; simpa using h

@[simp] theorem given_event (d : Law α) (e f : α → Bool) (h : 0 < d.data.mass e) :
    (d.given e h).data.mass f = d.data.mass (fun x => e x && f x) := filter_mass _ _ _

theorem given_iff (d : Law α) (e f : α → Bool) (h : 0 < d.data.mass e) (r : Risk) :
    (d.given e h).AtMost f r ↔
      r.den * d.data.mass (fun x => e x && f x) ≤ r.num * d.data.mass e := by
  simp [AtMost,total]

def Tail (d : Law α) (x : α → Nat) (b : Nat) (r : Risk) :=
  d.AtMost (fun a => decide (b < x a)) r

instance (d : Law α) (x : α → Nat) (b : Nat) (r : Risk) : Decidable (d.Tail x b r) := by
  unfold Tail; infer_instance

/-- Push an input percentile through a deterministic bound. -/
theorem transfer {d : Law α} {x y : α → Nat} {a b : Nat} {r : Risk}
    (tail : d.Tail x a r) (bound : ∀ s, x s ≤ a → y s ≤ b) : d.Tail y b r := by
  apply weaken tail
  intro s hs
  simp only [decide_eq_true_eq] at hs ⊢
  exact Nat.lt_of_not_ge fun h => Nat.not_le_of_lt hs (bound s h)

/-- The existing raw-weight tail predicate is equivalent to an exact
rational bound when the allowed mass is rounded down, never up. -/
theorem tail_iff {R : Type} (I : Iface R) (p : Prog I.Op I.St) (d : Law I.St)
    (r : R) (b : Nat) (ε : Risk) :
    d.Tail (fun s => (cost I p s).get r) b ε ↔
      TailBound I p d.data r b (ε.num * d.total / ε.den) := by
  unfold Tail AtMost TailBound
  rw [Nat.le_div_iff_mul_le ε.positive, Nat.mul_comm ε.den]

end Law
end FormLang.Statistics
