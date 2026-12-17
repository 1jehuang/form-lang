import FormLang.Stage2.ModuleGuestBlocked
import FormLang.Stage2.ModuleGuestRootRow

/-! The imported and local passes require a declaration keyword, but the
header itself has not been parsed yet. -/
namespace FormLang.Stage2.ModuleGuest.Root
open ProofJobs ProofSource SelfHost SelfHost.Stage1

/-- Any live, nonempty declaration-pass row either halts with a refusal or
reaches `header`. Only the initial token is inspected at this stage. -/
theorem decideHeader {s : St} {line : Cells} {sep : Nat} (ne : line ≠ [])
    (clean : ∀ c ∈ line, c ≠ 0 ∧ c ≠ 10 ∧ c ≤ 127) (endCh : sep = 10 ∨ sep = 0)
    (data : At s.mem (s.regs R.line) (line ++ [sep])) (mode : s.regs R.mode ≠ 0) :
    Blocked B.row s ∨ (declaration line = true ∧ ∃ t, Header line s t) := by
  obtain ⟨t,r⟩ := row clean endCh (.inl ne) data
  have nonzero : t.regs R.mode ≠ 0 := by
    rw [r.regs _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact mode
  by_cases decl : declaration line = true
  · obtain ⟨path,p⟩ := declared r decl
    exact .inr ⟨decl,t,r.run.trans (path.trans (.yes (decide_eq_true nonzero) .refl)),
      r.mem,r.stop,p,r.defKey,r.regs⟩
  have miss : token line ≠ ascii "def" ∧ token line ≠ ascii "theorem" := by
    simpa [declaration] using decl
  have tests : Run B.dispatch t (B.dispatch.drop 3) t :=
    .no (decide_eq_false (not_not_intro r.start))
      (.no (decide_eq_false (mt r.defKey.mp miss.1))
        (.no (decide_eq_false (mt r.thmKey.mp miss.2)) .refl))
  left
  by_cases imported : t.regs R.mode = 1
  · exact (Blocked.bad_import (s := t)).same (r.run.trans (tests.trans
      (.yes (decide_eq_true imported) .refl))) r.mem
  exact (Blocked.invalid (s := t)).same (r.run.trans (tests.trans
    (.no (decide_eq_false imported) (.yes (decide_eq_true nonzero) .refl)))) r.mem

end FormLang.Stage2.ModuleGuest.Root
