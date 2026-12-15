import FormLang.Architecture.ServicePlatformInvokeStep

namespace FormLang.Architecture.ServicePlatformInvokeCuts
open Backend.X64

theorem split {P : List XInstr} {s p : Int} {x y : XSt} {n j : Nat}
    (h : XSteps P s x p y n) (le : j ≤ n) :
    ∃ a z, XSteps P s x a z j ∧ XSteps P a z p y (n-j) := by
  induction j generalizing s x n with
  | zero => exact ⟨s, x, .refl, h⟩
  | succ j ih =>
    cases h with
    | refl => omega
    | step hf hn tail =>
      obtain ⟨a, z, pre, post⟩ := ih tail (Nat.le_of_succ_le_succ le)
      exact ⟨a, z, .step hf hn pre, by rwa [Nat.succ_sub_succ_eq_sub]⟩

theorem unique {P : List XInstr} {s p q : Int} {x y z : XSt} {n : Nat}
    (h : XSteps P s x p y n) (g : XSteps P s x q z n) : p = q ∧ y = z := by
  induction h generalizing q z with
  | refl => cases g; exact ⟨rfl, rfl⟩
  | step hf hn _ ih =>
    cases g with
    | step gf gn tail =>
      cases Option.some.inj (hf.symm.trans gf)
      cases Option.some.inj (hn.symm.trans gn)
      exact ih tail

theorem before {P : List XInstr} {s p q : Int} {x y z : XSt} {j n : Nat}
    (h : XSteps P s x p y n) (pre : XSteps P s x q z j) (lt : j < n) :
    ∃ i r, fetchX P q = some i ∧ next i q z = some r ∧ i ≠ .ret := by
  obtain ⟨a, w, cut, tail⟩ := split h (Nat.le_of_lt lt)
  obtain ⟨rfl, rfl⟩ := unique pre cut
  have pos := Nat.sub_pos_of_lt lt
  generalize n - j = k at pos tail
  cases tail with
  | refl => omega
  | step hf hn _ =>
    exact ⟨_, _, hf, hn, by rintro rfl; simp [next] at hn⟩

end FormLang.Architecture.ServicePlatformInvokeCuts
