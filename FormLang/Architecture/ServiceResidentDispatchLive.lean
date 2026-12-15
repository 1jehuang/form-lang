import FormLang.Architecture.ServiceResidentAdmission
import FormLang.Architecture.ServiceResidentCallsLive
import FormLang.Architecture.ServiceResidentWitnessImage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Admission
open Backend.X64 Sys.KService Sys.KServiceSession Sys.KResident

/-- The paid invocation decodes from the active state's text. The execution,
reset, readback and projected cost all use the same invocation witnesses. -/
theorem Run.live {x i scratch gf q r y k ram} (hi : i < 16)
    (text : ServicePilotLiveDecode.Text (ServicePilotLoadedRun.load resident ram) x)
    (path : Run x i scratch gf (.run q) r y k) :
    ∃ c u v out n w, ServiceResidentStage.Handoff q (issue x i) c ∧
      ServicePilotNormal.Execution resident q c scratch
        (fun a => UInt8.ofNat (Scrub.Low.byte c a)) gf u v out n ∧
      ServiceResidentCalls.Decoded resident ram (ServicePilotNormal.guest resident c u) v n ∧
      ServiceResidentReset.Complete q (issue x i) c out w ∧
      y = ServicePilotRestoreRaw.raw w c.m.mem ∧ r = Guest.Low.Wrapper.response w ∧
      k = ServiceResidentStage.cost q.code.length + (n+3) + 4126 := by
  cases path with
  | invoke hand e result =>
    refine ⟨_,_,_,_,_,_,hand,e,ServiceResidentCalls.decoded resident_image e.start.entry e.run ?_,
      result,rfl,rfl,rfl⟩
    intro a lo hiText
    exact (e.start.prepared.controller a (by omega)).trans
      ((e.start.saved.controller a (by omega)).trans
        ((hand.frame a (by omega) (.inr (by omega))).trans
          ((Admission.frame x hi a (.inr (by omega))).trans (text a lo hiText))))

#print axioms Run.live
end FormLang.Architecture.ServiceResidentWitnessElf.Admission
