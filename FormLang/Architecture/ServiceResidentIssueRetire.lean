import FormLang.Architecture.ServiceResidentIssueTurns
import FormLang.Architecture.ServiceResidentSubmitFinal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)
open ServiceResident ServiceResidentWipe.Scrub

/-- In the fixed 64-bit resident projection, retire the final live CPU and
certify the wipe at its return address without resetting the machine. -/
theorem Completion.closed {ram f h origin x b bs es u z rs xs a k}
    (d : Completion ram f h origin x b bs es u z rs xs a k) {input output st j}
    (wire : Session input output h (b::bs) es u)
    (w : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs))) :
    Controller.CleanStage z ∧ Shutdown origin z (Traffic.schedule h (b::bs)) st j ∧
    ServiceResidentBus.Certified (Return.afterRet (returnState z (st (j-1)))) 0x1003da true 20524 := by
  obtain ⟨_, supply⟩ := Traffic.success_iff.mp w
  have shut := (shutdown_of_live wire d.live d.terminal d.kept.saved (Nat.le_refl _) supply).2
  refine ⟨d.kept.stage, shut, ServiceResidentBus.certify
    ⟨ret_link (clean := true) ?_ shut.ret.eax, (same_pages Return.wipeCode).mp shut.ready⟩⟩
  rw [shut.ret.same]
  exact d.kept.text

#print axioms Completion.closed
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
