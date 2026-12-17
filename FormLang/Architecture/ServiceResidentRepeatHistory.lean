import FormLang.Architecture.ServiceResidentRepeatCounter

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
theorem trace {ram f h origin prior x bs rs es z xs ops a k}
    (p : Issue.Trace ram f h origin prior x bs rs es z xs ops a k)
    (small : counter x ≤ prior.count) : Packet.Each Within es xs := by
  induction p with
  | stop => exact .nil
  | turn t _ ih =>
    obtain ⟨live, _, eq⟩ := Controller.load t.valid t.cursor t.before t.table
    refine Packet.Each.append (sweep t.path.steps ?_) (ih t.path.count)
    rwa [live.seq, eq]

theorem history {ram origin f h b bs trace after book st j y v z rs xs a k}
    (result : Issue.Result ram origin f h b bs trace after book st j y v z rs xs a k) :
    Packet.Each Within trace.entries xs := by
  have zero : counter (machine y) = 0 := by
    have eq := result.path.measure.count
    rw [result.invoked] at eq
    omega
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, entries, states, _, _, first, rest⟩ := result.path.path
  rw [entries, states]
  exact Packet.Each.append (sweep first.steps (by rw [zero]; exact Nat.zero_le _))
    (Repeat.trace rest.steps first.count)

#print axioms trace
#print axioms history

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
