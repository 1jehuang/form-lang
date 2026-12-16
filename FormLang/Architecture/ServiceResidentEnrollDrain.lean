import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResident

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Drain the session from the installed machine in the fixed 64-bit resident projection. -/
theorem Installed.drain {ram x h v input output bs es u} (a : Installed ram x h v)
    (wire : Session input output h bs es u) (f : Controller.Inputs) :
    ∃ rs y k, Sys.KReady.Progress.Rounds (Sys.Kernel.rec 15) (bs.map Batch.mask) rs
      (Sys.Kernel.rec u.cursor) ∧ Controller.Drained ram f h h.start (machine v) bs rs es u y k := by
  obtain ⟨_,cur,legal⟩ := Sys.KReady.Progress.session_order wire
  obtain ⟨rs,tr,_⟩ := Sys.KReady.Progress.rounds_exist (show 15 < 16 by decide) legal
  rw [← cur] at tr
  cases wire with
  | run _ d =>
    obtain ⟨y,k,run⟩ := Controller.loop d (by change 15 < 16; decide) a.ready a.ring
      (by rw [a.zero]; exact Nat.zero_le _) tr f
    exact ⟨rs,y,k,tr,run⟩

#print axioms Installed.drain

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
