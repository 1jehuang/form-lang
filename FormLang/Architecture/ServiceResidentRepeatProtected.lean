import FormLang.Architecture.ServiceResidentRepeatView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

open Scrub.Low (byte)

theorem Protected.stage {owner : Nat} {x y : XSt} (p : Protected owner x y)
    (lo : owner < 16) (clean : Controller.CleanStage x) : Controller.CleanStage y := by
  intro a ha hb
  rw [← clean a ha hb, byte, byte, p]
  all_goals simp only [Scheduler.Private, Scheduler.GP, Issue.Away, cell] <;> omega

theorem Protected.account {owner : Nat} {x y : XSt} (p : Protected owner x y)
    {i : Nat} (hi : i < 16) (ne : owner ≠ i) :
    Admission.account Admission.bankLayout y i = Admission.account Admission.bankLayout x i := by
  simp only [Admission.account, Admission.bankLayout, show (2:Nat)^4 = 16 by rfl]
  rw [p (0x11b800 + 16*i), p (0x11b808 + 16*i)]
  all_goals simp only [Scheduler.Private, Scheduler.GP, Issue.Away] <;> omega

#print axioms Protected.stage
#print axioms Protected.account

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
