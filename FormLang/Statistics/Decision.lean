import FormLang.Statistics.Selection
import FormLang.Statistics.Moments

/-! Bayesian update and experiment design for finite hypotheses. A test has
binary outcomes with a common likelihood denominator across hypotheses.
All decision losses and collection fees use the same nonnegative units. -/
namespace FormLang.Statistics
variable {H A : Type}

structure Test (H : Type) where
  den : Nat
  positive : 0 < den
  yes : H → Nat
  valid : ∀ h, yes h ≤ den
  fee : Nat

namespace Test

def likelihood (t : Test H) (b : Bool) (h : H) := if b then t.yes h else t.den - t.yes h

def update (t : Test H) (d : Law H) (b : Bool) : Dist H :=
  d.data.map fun x => (x.1 * t.likelihood b x.2,x.2)

def posterior (t : Test H) (d : Law H) (b : Bool) (possible : 0 < weight (t.update d b)) : Law H :=
  ⟨t.update d b,possible⟩

theorem bayes (t : Test H) (d : Law H) (b : Bool) (possible : 0 < weight (t.update d b))
    (event : H → Bool) :
    ((t.posterior d b possible).probability event).num =
      weightedSum d.data (fun h => if event h then t.likelihood b h else 0) ∧
    ((t.posterior d b possible).probability event).den = weightedSum d.data (t.likelihood b) := by
  change (t.update d b).mass event = _ ∧ (t.update d b).mass (fun _ => true) = _
  unfold update
  generalize d.data = xs
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    simp only [Dist.mass,List.map_cons,List.foldr_cons,weightedSum] at ih ⊢
    rw [ih.1,ih.2]; cases event x.2 <;> simp

/-- Zero-mass observations have zero influence on the decision, with no
attempt to construct an undefined posterior for them. -/
def score (t : Test H) (d : Law H) (loss : A → H → Nat) (b : Bool) (a : A) : Nat :=
  weightedSum (t.update d b) (loss a)

def act (t : Test H) (d : Law H) (loss : A → H → Nat) (pool : Choices A) (b : Bool) :=
  (pool.minimize fun a => ⟨t.score d loss b a,1,by decide⟩).val

theorem act_best (t : Test H) (d : Law H) (loss : A → H → Nat) (pool : Choices A)
    (b : Bool) {a : A} (ha : a ∈ pool) :
    t.score d loss b (t.act d loss pool b) ≤ t.score d loss b a := by
  have h := (pool.minimize fun a => ⟨t.score d loss b a,1,by decide⟩).property.2 a ha
  change t.score d loss b (t.act d loss pool b) * 1 ≤ t.score d loss b a * 1 at h
  simpa using h

private theorem split_sum (t : Test H) (xs : Dist H) (f : H → Nat) :
    weightedSum (xs.map fun x => (x.1 * t.likelihood true x.2,x.2)) f +
    weightedSum (xs.map fun x => (x.1 * t.likelihood false x.2,x.2)) f = weightedSum xs f * t.den := by
  induction xs with
  | nil => simp [weightedSum]
  | cons x xs ih =>
    simp only [weightedSum,List.map_cons,List.foldr_cons] at ih ⊢
    have eq : x.1*t.likelihood true x.2*f x.2 + x.1*t.likelihood false x.2*f x.2 =
        x.1*f x.2*t.den := by
      rw [← Nat.add_mul,← Nat.mul_add]
      simp [likelihood,Nat.add_sub_of_le (t.valid x.2),Nat.mul_comm,Nat.mul_left_comm]
    rw [Nat.add_mul]; omega

def informed (t : Test H) (d : Law H) (loss : A → H → Nat) (pool : Choices A) :=
  t.score d loss true (t.act d loss pool true) + t.score d loss false (t.act d loss pool false)

/-- The value of free information is nonnegative against every fixed action. -/
theorem information (t : Test H) (d : Law H) (loss : A → H → Nat) (pool : Choices A)
    {a : A} (ha : a ∈ pool) : t.informed d loss pool ≤ weightedSum d.data (loss a) * t.den := by
  rw [← split_sum]
  exact Nat.add_le_add (act_best t d loss pool true ha) (act_best t d loss pool false ha)

def price (t : Test H) (d : Law H) (loss : A → H → Nat) (pool : Choices A) : Loss :=
  ⟨t.informed d loss pool + t.fee * (d.total * t.den),d.total*t.den,Nat.mul_pos d.positive t.positive⟩

/-- Always allow declining the test. This experiment supplies no information. -/
def skip : Test H := ⟨1,by decide,fun _ => 1,fun _ => by decide,0⟩

def design (d : Law H) (loss : A → H → Nat) (pool : Choices A) (tests : List (Test H)) :=
  (Choices.minimize ⟨skip,tests⟩ fun t => t.price d loss pool).val

theorem design_best (d : Law H) (loss : A → H → Nat) (pool : Choices A) (tests : List (Test H)) :
    design d loss pool tests ∈ skip::tests ∧ ∀ t ∈ skip::tests,
      (design d loss pool tests).price d loss pool ≤ t.price d loss pool :=
  (Choices.minimize ⟨skip,tests⟩ fun t => t.price d loss pool).property

end Test
end FormLang.Statistics
