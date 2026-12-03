import FormLang.Gap

/-!
# Online policies: competitive ratios

When the future is unknown (caching, compaction, scheduling), exact optimality is
replaced by a proven competitive ratio against every program meeting the same
specification on resource `r`: `cost P ≤ α · cost Q + β`.
-/

namespace FormLang
variable {R : Type}

def Competitive (I : Iface R) (spec : I.St → I.St → Prop) (r : R) (α β : Nat)
    (P : Prog I.Op I.St) : Prop :=
  Meets I spec P ∧ ∀ Q, Meets I spec Q → ∀ s, (cost I P s).get r ≤ α * (cost I Q s).get r + β

/-- Optimal is 1-competitive with no additive term. -/
theorem Competitive.of_optimal {I : Iface R} {spec : I.St → I.St → Prop} {P : Prog I.Op I.St}
    (h : Optimal I spec P) (r : R) : Competitive I spec r 1 0 P :=
  ⟨h.1, fun Q hQ s => by have := h.2 Q hQ s r; omega⟩

/-- **Competitive ratios transfer down** through cost-complete layers unchanged. -/
theorem Impl.competitive_transfer {I L : Iface R} (A : Impl I L) (hc : A.Complete)
    {spec : I.St → I.St → Prop} {r : R} {α β : Nat} {P : Prog I.Op I.St}
    (hP : Competitive I spec r α β P) : Competitive L (A.pull spec) r α β (A.compile P) := by
  refine ⟨fun t => ?_, fun Q hQ t => ?_⟩
  · show spec (A.abs t) (A.abs (post L (A.compile P) t))
    rw [A.post_compile]; exact hP.1 _
  · obtain ⟨Q', hQ'⟩ := hc.2 Q
    have meets : Meets I spec Q' := by
      intro s
      obtain ⟨t0, rfl⟩ := hc.1 s
      have h := hQ t0
      simp only [Impl.pull] at h
      rw [(hQ' t0).1] at h
      exact h
    rw [A.cost_compile]
    have h1 := hP.2 Q' meets (A.abs t)
    have h2 := (hQ' t).2 r
    exact Nat.le_trans h1 (Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _)

end FormLang
