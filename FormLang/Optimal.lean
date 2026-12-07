import FormLang.Refine

/-!
# Optimality, cost-complete interfaces (ε = 0), and monotone improvement

* A program is **optimal at a layer** for a specification if no other program
  over that layer meeting the specification costs less, from any start state.
* An implementation is **cost-complete** if nothing written directly against the
  lower layer can beat the interface: every lower program has an upper program
  with the same abstract effect and no greater cost. This is ε = 0.
* `optimal_transfer`: optimal at a cost-complete layer ⇒ optimal on the layer below.
* `Complete.comp`: cost-completeness stacks, so optimal at the top layer means
  optimal on the machine (`optimal_on_machine`).
* `exec_mono`: making a lower layer cheaper (same behaviour, pointwise ≤ cost)
  never breaks a cost bound proven above it.
-/

namespace FormLang

variable {R : Type}

/-- A specification on states: from `s`, the program must reach a state `s'` with `spec s s'`. -/
def Meets (I : Iface R) (spec : I.St → I.St → Prop) (P : Prog I.Op I.St) : Prop :=
  ∀ s, spec s (post I P s)

/-- `P` is optimal at layer `I`: it meets `spec`, and every program that meets
`spec` costs at least as much, on every resource, from every state. -/
def Optimal (I : Iface R) (spec : I.St → I.St → Prop) (P : Prog I.Op I.St) : Prop :=
  Meets I spec P ∧ ∀ Q, Meets I spec Q → ∀ s, cost I P s ≤ cost I Q s

namespace Impl
variable {I L M : Iface R}

/-- ε = 0: every abstract state is represented, and no lower-layer program
beats the interface. -/
def Complete (A : Impl I L) : Prop :=
  (∀ s, ∃ t, A.abs t = s) ∧
  ∀ Q : Prog L.Op L.St, ∃ Q' : Prog I.Op I.St, ∀ t,
    A.abs (post L Q t) = post I Q' (A.abs t) ∧ cost I Q' (A.abs t) ≤ cost L Q t

/-- Completeness cannot hold if a permitted lower program can turn a hidden
state distinction into an upper-visible result. This obstruction is semantic:
no choice of instruction selector or cost estimate repairs the interface. -/
theorem not_complete_of_distinguishable (A : Impl I L) (Q : Prog L.Op L.St)
    {u v : L.St} (same : A.abs u = A.abs v)
    (different : A.abs (post L Q u) ≠ A.abs (post L Q v)) : ¬ A.Complete := by
  intro h
  obtain ⟨P, covers⟩ := h.2 Q
  exact different ((covers u).1.trans (same ▸ (covers v).1.symm))

/-- The specification seen through the abstraction. -/
def pull (A : Impl I L) (spec : I.St → I.St → Prop) : L.St → L.St → Prop :=
  fun t t' => spec (A.abs t) (A.abs t')

/-- **Zero-cost layering.** Optimal at a cost-complete layer ⇒ optimal below it. -/
theorem optimal_transfer (A : Impl I L) (hc : A.Complete) {spec : I.St → I.St → Prop}
    {P : Prog I.Op I.St} (hP : Optimal I spec P) :
    Optimal L (A.pull spec) (A.compile P) := by
  refine ⟨fun t => ?_, fun Q hQ t => ?_⟩
  · show spec (A.abs t) (A.abs (post L (A.compile P) t))
    rw [A.post_compile]; exact hP.1 _
  · obtain ⟨Q', hQ'⟩ := hc.2 Q
    have meets : Meets I spec Q' := by
      intro s
      obtain ⟨t0, rfl⟩ := hc.1 s
      have h := hQ t0
      simp only [pull] at h
      rw [(hQ' t0).1] at h
      exact h
    rw [A.cost_compile]
    exact Cost.le_trans (hP.2 Q' meets _) (hQ' t).2

/-- **Cost-completeness stacks.** -/
theorem Complete.comp {A : Impl I L} {B : Impl L M} (hA : A.Complete) (hB : B.Complete) :
    (A.comp B).Complete := by
  refine ⟨fun s => ?_, fun Q => ?_⟩
  · obtain ⟨l, rfl⟩ := hA.1 s
    obtain ⟨m, rfl⟩ := hB.1 l
    exact ⟨m, rfl⟩
  · obtain ⟨Q1, h1⟩ := hB.2 Q
    obtain ⟨Q2, h2⟩ := hA.2 Q1
    refine ⟨Q2, fun t => ⟨?_, ?_⟩⟩
    · show A.abs (B.abs (post M Q t)) = post I Q2 (A.abs (B.abs t))
      rw [(h1 t).1, (h2 (B.abs t)).1]
    · exact Cost.le_trans (h2 (B.abs t)).2 (h1 t).2

/-- **Optimal at your layer ⇒ optimal on the machine**, through two layers. Longer
stacks follow by iterating `Complete.comp`. -/
theorem optimal_on_machine {A : Impl I L} {B : Impl L M} (hA : A.Complete) (hB : B.Complete)
    {spec : I.St → I.St → Prop} {P : Prog I.Op I.St} (hP : Optimal I spec P) :
    Optimal M ((A.comp B).pull spec) ((A.comp B).compile P) :=
  optimal_transfer (A.comp B) (Complete.comp hA hB) hP

end Impl

/-! ## Monotone improvement -/

section Mono
variable {Op St : Type}

/-- `step'` improves `step`: identical behaviour, pointwise no more cost. -/
def Improves (step' step : Op → St → St × Cost R) : Prop :=
  ∀ o s, (step' o s).1 = (step o s).1 ∧ (step' o s).2 ≤ (step o s).2

theorem seqC_mono {f f' g g' : St → St × Cost R}
    (hf : ∀ s, (f' s).1 = (f s).1 ∧ (f' s).2 ≤ (f s).2)
    (hg : ∀ s, (g' s).1 = (g s).1 ∧ (g' s).2 ≤ (g s).2) :
    ∀ s, (seqC f' g' s).1 = (seqC f g s).1 ∧ (seqC f' g' s).2 ≤ (seqC f g s).2 := by
  intro s
  simp only [seqC]
  rw [(hf s).1]
  exact ⟨(hg _).1, Cost.add_le_add (hf s).2 (hg _).2⟩

theorem iterC_mono {f f' : St → St × Cost R}
    (hf : ∀ s, (f' s).1 = (f s).1 ∧ (f' s).2 ≤ (f s).2) :
    ∀ n s, (iterC f' n s).1 = (iterC f n s).1 ∧ (iterC f' n s).2 ≤ (iterC f n s).2
  | 0, _ => ⟨rfl, Cost.le_refl _⟩
  | n + 1, s => seqC_mono hf (iterC_mono hf n) s

/-- **Improvements below never break proofs above.** Every program keeps its
behaviour and costs no more, so every proven upper bound still holds. -/
theorem exec_mono {step' step : Op → St → St × Cost R} (h : Improves step' step) :
    ∀ P s, (exec step' P s).1 = (exec step P s).1 ∧ (exec step' P s).2 ≤ (exec step P s).2 := by
  intro P
  induction P with
  | op o => exact h o
  | skip => intro _; exact ⟨rfl, Cost.le_refl _⟩
  | seq p q hp hq => exact seqC_mono hp hq
  | ite c p q hp hq =>
    intro s; simp only [exec]
    cases c s
    · exact hq s
    · exact hp s
  | rep n p hp => exact iterC_mono hp n

theorem bound_preserved {step' step : Op → St → St × Cost R} (h : Improves step' step)
    {P : Prog Op St} {b : St → Cost R} (hb : ∀ s, (exec step P s).2 ≤ b s) :
    ∀ s, (exec step' P s).2 ≤ b s :=
  fun s => Cost.le_trans (exec_mono h P s).2 (hb s)

end Mono
end FormLang
