import FormLang.Architecture.ServiceResidentPrimeRun
import FormLang.Architecture.ServiceResidentPrimeSites
import FormLang.Architecture.ServiceResidentPrimeArithmetic
import FormLang.Architecture.ServiceResidentPrimeClear

/-! Follow the two actual loop back edges symbolically. In particular the
second store of each clear and the link write use post-increment addresses. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Prime

private theorem next {s t : S} {op : Op} {k pc n : Nat}
    (f : ∀ {m}, Text m → fetch m pc = some (op,k)) (eq : s.pc = pc)
    (lt : pc ≠ 0x11e1e2) (ok : Safe s op) (rest : Path (act op k s) t n) :
    Path s t (n+1) := by
  apply Path.fire _ _ ok rest
  · rw [eq]; exact lt
  · rw [eq]; exact f

theorem begin_run (s : S) (pc : s.pc = 0x1003d5) (sp : s.sp = 0x11b020) :
    Path s (clearing s 0) 5 := by
  refine next at_1003d5 pc (by decide) (by change sub s.sp 8 = _; rw [sp]; rfl) ?_
  refine next at_11e160 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e165 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e16a (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e175 (by simp only [act, pc]) (by decide) trivial ?_
  simp only [act, pc, sp, clearing, called, cleared]
  exact .refl _

theorem clear_one (s : S) (i : Nat) (lt : i < 256) :
    Path (clearing s i) (clearing s (i+1)) 5 := by
  obtain ⟨a,b⟩ := clear_stores s i lt
  have pc : (clearing s i).pc = 0x11e180 := ite_eq_right (Nat.ne_of_lt lt)
  rw [← clear_iter s i lt]
  refine next at_11e180 pc (by decide) a ?_
  refine next at_11e187 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e18b (by simp only [act, pc]) (by decide) b ?_
  refine next at_11e193 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e199 (by simp only [act, pc]) (by decide) trivial ?_
  exact .refl _

theorem cleared_path (s : S) (j : Nat) (lim : j ≤ 256) :
    Path (clearing s 0) (clearing s j) (5*j) := by
  induction j with
  | zero => exact .refl _
  | succ i ih => rw [Nat.mul_succ]; exact (ih (by omega)).trans (clear_one s i lim)

theorem middle (s : S) : Path (clearing s 256) (linking s 0) 5 := by
  have pc : (clearing s 256).pc = 0x11e19b := rfl
  refine next at_11e19b pc (by decide) (by exact .inr ⟨⟨by decide,by decide⟩,by decide⟩) ?_
  refine next at_11e1a7 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1ac (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1ae (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1b5 (by simp only [act, pc]) (by decide) trivial ?_
  exact .refl _

theorem link_one (s : S) (i : Nat) (lt : i < 16) :
    Path (linking s i) (linking s (i+1)) 8 := by
  have pc : (linking s i).pc = 0x11e1c0 := ite_eq_right (Nat.ne_of_lt lt)
  rw [← link_iter s i lt]
  refine next at_11e1c0 pc (by decide) trivial ?_
  refine next at_11e1c3 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1c7 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1c9 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1cc (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1d4 (by simp only [act, pc]) (by decide) (link_store s i lt) ?_
  refine next at_11e1d8 (by simp only [act, pc]) (by decide) trivial ?_
  refine next at_11e1db (by simp only [act, pc]) (by decide) trivial ?_
  exact .refl _

theorem linked_path (s : S) (j : Nat) (lim : j ≤ 16) :
    Path (linking s 0) (linking s j) (8*j) := by
  induction j with
  | zero => exact .refl _
  | succ i ih => rw [Nat.mul_succ]; exact (ih (by omega)).trans (link_one s i lim)

theorem path (s : S) (pc : s.pc = 0x1003d5) (sp : s.sp = 0x11b020) :
    Path s (finish s) 1419 := by
  have last : Path (linking s 16) (finish s) 1 :=
    .fire (by change 0x11e1dd ≠ 0x11e1e2; decide) at_11e1dd trivial (.refl _)
  exact (begin_run s pc sp).trans ((cleared_path s 256 (by decide)).trans
    ((middle s).trans ((linked_path s 16 (by decide)).trans last)))

#print axioms begin_run
#print axioms cleared_path
#print axioms middle
#print axioms linked_path
#print axioms path
end FormLang.Architecture.ServiceResidentWitnessElf.Prime
