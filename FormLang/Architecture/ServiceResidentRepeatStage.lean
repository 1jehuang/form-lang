import FormLang.Architecture.ServiceResidentRepeatBatch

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

/-- Memory-only transport in the fixed 64-bit resident projection. -/
theorem stable {ram nonce n bank fs x} {z : XSt}
    (l : Controller.Live ram nonce n bank fs x) (clean : Controller.CleanStage x)
    (mem : z.m.mem = x.m.mem) : Admission.Holds bank z ∧ Controller.CleanStage z ∧
      z.m.mem 0x11b400 = n ∧ z.m.mem 0x11b408 = nonce ∧ counter z = counter x := by
  refine ⟨l.held.transport (fun a _ _ => congrFun mem a), ?_,
    (congrFun mem _).trans l.seq, (congrFun mem _).trans l.boot, congrFun mem _⟩
  intro a lo hi
  rw [← clean a lo hi, Scrub.Low.byte, Scrub.Low.byte, mem]

#print axioms stable
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
