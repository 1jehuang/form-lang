import FormLang.Architecture.ServiceResidentRoundtrip

namespace FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
open Roundtrip (Port Ready Turn Session Safe Final records Leg)

/-- In the fixed 64-bit projection, even disabled slots have word-sized balances. -/
theorem words {ram x h s} (a : Enroll.Prepared ram x h s) (ok : h.Valid) :
    Issue.Words (machine s) := by
  intro i hi
  rw [a.ready.held i hi]
  unfold Sys.KResident.bank
  cases found : h.accounts.lookup i with
  | none => exact ⟨by decide, by decide⟩
  | some b =>
    obtain ⟨xs, ys, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact ok.balances (i, b) (by rw [eq]; simp)

#print axioms words
end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
