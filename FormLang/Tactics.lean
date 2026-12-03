import FormLang.Gap

/-!
# Reusable proof principles

* `complete_of_ops`: cost-completeness reduces to a per-operation check when the
  abstraction is invertible. Each lower operation must be expressible at the
  upper layer at no extra cost.
* `potential_bound`: the standard lower-bound technique. If every operation
  raises a potential `Φ` by at most what it spends on resource `r`, then every
  program spends at least the total rise in `Φ`.
-/

namespace FormLang
variable {R : Type}

/-- Translate a program over `Op`/`St` into one over `Op'`/`St'`, mapping each
operation to a program and reading branch conditions through `rep`. -/
def Prog.lift {Op St Op' St' : Type} (back : Op → Prog Op' St') (rep : St' → St) :
    Prog Op St → Prog Op' St'
  | .op o => back o
  | .skip => .skip
  | .seq p q => .seq (Prog.lift back rep p) (Prog.lift back rep q)
  | .ite c p q => .ite (fun s => c (rep s)) (Prog.lift back rep p) (Prog.lift back rep q)
  | .rep n p => .rep n (Prog.lift back rep p)

namespace Impl
variable {I L : Iface R}

theorem complete_of_ops (A : Impl I L) (rep : I.St → L.St)
    (hrep : ∀ t, rep (A.abs t) = t) (hsurj : ∀ s, A.abs (rep s) = s)
    (back : L.Op → Prog I.Op I.St)
    (hback : ∀ o t, A.abs (L.step o t).1 = post I (back o) (A.abs t) ∧
                    cost I (back o) (A.abs t) ≤ (L.step o t).2) :
    A.Complete := by
  refine ⟨fun s => ⟨rep s, hsurj s⟩, fun Q => ?_⟩
  let tr := Prog.lift back rep
  refine ⟨tr Q, ?_⟩
  -- invariant, by induction on Q
  have key : ∀ Q t, A.abs (post L Q t) = post I (tr Q) (A.abs t) ∧
      cost I (tr Q) (A.abs t) ≤ cost L Q t := by
    intro Q
    induction Q with
    | op o => exact hback o
    | skip => intro t; exact ⟨rfl, Cost.le_refl _⟩
    | seq p q hp hq =>
      intro t
      have e := (hp t).1
      refine ⟨?_, ?_⟩
      · show A.abs (post L q (post L p t)) = post I (tr q) (post I (tr p) (A.abs t))
        rw [← e]; exact (hq _).1
      · show cost I (tr p) (A.abs t) + cost I (tr q) (post I (tr p) (A.abs t)) ≤
          cost L p t + cost L q (post L p t)
        rw [← e]; exact Cost.add_le_add (hp t).2 (hq _).2
    | ite c p q hp hq =>
      intro t
      show A.abs (exec L.step (.ite c p q) t).1 = (exec I.step (.ite _ (tr p) (tr q)) (A.abs t)).1 ∧
        (exec I.step (.ite _ (tr p) (tr q)) (A.abs t)).2 ≤ (exec L.step (.ite c p q) t).2
      simp only [exec, hrep]
      cases c t
      · exact hq t
      · exact hp t
    | rep n p hp =>
      intro t
      show A.abs (iterC (exec L.step p) n t).1 = (iterC (exec I.step (tr p)) n (A.abs t)).1 ∧
        (iterC (exec I.step (tr p)) n (A.abs t)).2 ≤ (iterC (exec L.step p) n t).2
      induction n generalizing t with
      | zero => exact ⟨rfl, Cost.le_refl _⟩
      | succ n ih =>
        simp only [iterC, seqC]
        have e := (hp t).1
        have e' : A.abs (exec L.step p t).1 = (exec I.step (tr p) (A.abs t)).1 := e
        rw [← e']
        exact ⟨(ih _).1, Cost.add_le_add (hp t).2 (ih _).2⟩
  exact key Q

end Impl

section Potential
variable {Op St : Type}

theorem potential_bound (step : Op → St → St × Cost R) (Φ : St → Nat) (r : R)
    (h : ∀ o s, Φ (step o s).1 ≤ Φ s + (step o s).2.get r) :
    ∀ P s, Φ (exec step P s).1 ≤ Φ s + (exec step P s).2.get r := by
  intro P
  induction P with
  | op o => exact h o
  | skip => intro s; exact Nat.le_add_right _ _
  | seq p q hp hq =>
    intro s
    simp only [exec, seqC, Cost.add_get]
    have := hq (exec step p s).1
    have := hp s
    omega
  | ite c p q hp hq =>
    intro s; simp only [exec]; cases c s
    · exact hq s
    · exact hp s
  | rep n p hp =>
    intro s
    show Φ (iterC (exec step p) n s).1 ≤ Φ s + (iterC (exec step p) n s).2.get r
    induction n generalizing s with
    | zero => exact Nat.le_add_right _ _
    | succ n ih =>
      simp only [iterC, seqC, Cost.add_get]
      have := ih (exec step p s).1
      have := hp s
      omega

end Potential
end FormLang
