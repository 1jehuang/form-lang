import FormLang.Architecture.ServiceResidentRepeat

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)

/-- Submission and selection preserve the live ports and permission mask. -/
theorem ports {ram origin h i count bank s u w b j y v f o}
    (a : Repeat.Leg ram origin h i count bank s u w b j y v f o) :
    Transmit.Ports o.sel ∧ o.sel.r 15 = h.enabled := by
  have p : Transmit.Ports (machine s) := ⟨a.loaded.start.status, a.loaded.start.port⟩
  exact ⟨Transmit.picked (Transmit.submitted p a.loaded.scan.front) a.pick,
    (Permit.picked a.pick).trans ((Permit.submitted a.loaded.scan.front).trans a.loaded.start.enabled)⟩

#print axioms ports

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
