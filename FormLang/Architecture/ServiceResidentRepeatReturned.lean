import FormLang.Architecture.ServiceResidentRepeatPartial
import FormLang.Architecture.ServiceResidentRepeatStage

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

/-- The fixed 64-bit resident return preserves an already clean stage.
This is the pre-scrub state, not execution of the scrub routine. -/
theorem Overflow.returned {ram origin nonce bank e es sel bad}
    (a : Overflow ram origin nonce bank e es sel bad) (u w : Status) (i r : Nat) (out : List UInt8) :
    ∃ v : S, Refusal.Recovery origin bad u w i r out v ∧ v.reads = i ∧ v.rx = r ∧ v.sent = out ∧
      Admission.Holds bank (machine v) ∧ Controller.CleanStage (machine v) ∧
      (machine v).m.mem 0x11b400 = 2^64-1 ∧ (machine v).m.mem 0x11b408 = nonce ∧
      counter (machine v) = counter sel := by
  obtain ⟨v, h⟩ := a.armed.recover u w i r out
  exact ⟨v, h, h.reads, h.rx, h.sent, Repeat.stable (z := machine v) a.live a.clean
    (h.mem.trans a.memory)⟩

#print axioms Overflow.returned
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
