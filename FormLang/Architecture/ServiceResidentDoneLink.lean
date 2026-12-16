import FormLang.Architecture.ServiceResidentMaskContract
import FormLang.Architecture.ServiceResidentDoneAttach
import FormLang.Architecture.ServiceResidentDoneKeep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- The selected mask state inherits DONE inputs from the installed header. -/
theorem input {ram cpu plan x ie opened data q s rs h st d f n v}
    (boot : Startup.Run ram cpu plan x)
    (r : Enroll.Fabric.execute x ie opened data q = some (.header s,rs))
    (a : Enroll.Installed ram x h s) (p : Mask.Path st d f n s v)
    (good : Mask.Selected d s v) :
    Text v.base.m.mem ∧ Content v.base.m.mem 0 ∧ Mask.Text v.base.m.mem ∧
      Prologue.Saved x v.base := by
  obtain ⟨text, magic⟩ := attached boot r
  have keep := p.keep
  obtain ⟨code, content⟩ := preserve text (n := 0) ⟨magic, a.ready.seq⟩ keep
  have saved := (Mask.live (v := v) a keep good.stack).2.2.2.1
  exact ⟨code, content, Mask.Text.keep (Mask.attached boot r) keep,
    saved.transport (fun _ _ _ => rfl)⟩

#print axioms input
end FormLang.Architecture.ServiceResidentWitnessElf.Done
