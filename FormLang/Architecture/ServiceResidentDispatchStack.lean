import FormLang.Architecture.ServiceResidentAdmission

namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 ServiceResidentReset
open ServicePilotResetHits (Preserved fills_preserved)

/-- The whole saved controller frame survives the issued stores, staging,
normal guest, reset and restoration of the raw page tables. -/
theorem Run.saved {x i scratch gf d r y k} (path : Run x i scratch gf d r y k)
    (hi : i < 16) (sp : x.r RSP = 0x11af90) (a : Nat)
    (lo : x.r RSP + 0x58 ≤ a) (top : a ≤ 0x11b018) : y.m.mem a = x.m.mem a := by
  have issued : (issue x i).r RSP = x.r RSP := by
    unfold issue
    cases choose x i <;> rfl
  refine Eq.trans ?_ (Admission.frame x hi a (.inl (by omega)))
  cases path with
  | reject | cancel => rfl
  | @invoke q c u z out n w hand e result =>
    have s := e.exit.terminal.toSupervisor
    have t := ServicePilotRecurring.retained resident_checks e
    have p : Preserved resident out (prime out) := by
      refine fills_preserved ⟨s.live.certified,t.tables,?_⟩ t.psc _
      rw [X86.root,t.cr3]; exact s.live.activeRoot
    have rsp := result.post.sp.symm.trans result.sp
    rw [ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
      result.post.frame _ (by unfold Written; omega),p.stack _ (by omega),
      e.result.above _ (by rw [hand.sp]; omega)]
    exact hand.saved _ (by omega) (by omega)

theorem Run.stack {x i scratch gf d r y k} (path : Run x i scratch gf d r y k)
    (hi : i < 16) (sp : x.r RSP = 0x11af90) : y.m.mem 0x11b018 = x.m.mem 0x11b018 :=
  path.saved hi sp _ (by omega) (Nat.le_refl _)

#print axioms Run.stack
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
