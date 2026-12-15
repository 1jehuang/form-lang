import FormLang.Architecture.ServiceResidentAdmission

namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 Sys.KService Sys.KResident

/-- No data is re-decoded from a fresh image. The reference decodes the
actual entry text. The selected live trace and the staging reset share the
actual RET state, not the endpoint of the reference. -/
theorem Run.live {ram x i device q r y k}
    (path : Run ram x i device (.run q) r y k) :
    ∃ c u v out n w, ServiceResidentStage.Handoff q (issue x i) c ∧
      Preemption.Invocation ram q c device u v out n ∧
      ServiceResidentReset.Complete q (issue x i) c out w ∧
      y = ServicePilotRestoreRaw.raw w c.m.mem ∧ r = Guest.Low.Wrapper.response w ∧
      k = ServiceResidentStage.cost q.code.length + (n+3) + 4126 := by
  cases path with
  | invoke hand e result => exact ⟨_,_,_,_,_,_,hand,e,result,rfl,rfl,rfl⟩

#print axioms Run.live
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
