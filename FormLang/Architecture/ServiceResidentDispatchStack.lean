import FormLang.Architecture.ServiceResidentAdmission

namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 ServiceResidentReset

/-- The whole saved controller frame survives the issued stores, staging,
possibly resumed guest, reset and restoration of the raw page tables. -/
theorem Run.saved {ram x i device d r y k} (path : Run ram x i device d r y k)
    (hi : i < 16) (sp : x.r RSP = 0x11af90) (a : Nat)
    (lo : x.r RSP + 0x58 ≤ a) (top : a ≤ 0x11b018) : y.m.mem a = x.m.mem a := by
  have issued : (issue x i).r RSP = x.r RSP := by
    unfold issue
    cases choose x i <;> rfl
  refine Eq.trans ?_ (Admission.frame x hi a (.inl (by omega)))
  cases path with
  | reject | cancel => rfl
  | @invoke q c u z out n w hand e result =>
    have p := e.fills
    have rsp := result.post.sp.symm.trans result.sp
    rw [ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
      result.post.frame _ (by unfold Written; omega),p.stack _ (by omega),
      e.result.above _ (by rw [hand.sp]; omega)]
    exact hand.saved _ (by omega) (by omega)

theorem Run.stack {ram x i device d r y k} (path : Run ram x i device d r y k)
    (hi : i < 16) (sp : x.r RSP = 0x11af90) : y.m.mem 0x11b018 = x.m.mem 0x11b018 :=
  path.saved hi sp _ (by omega) (Nat.le_refl _)

#print axioms Run.stack
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
