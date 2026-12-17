import FormLang.Architecture.ServiceResidentRepeatReplay
import FormLang.Architecture.ServiceResidentRepeatPartialMeter
import FormLang.Architecture.ServiceResidentRepeatPartialPrice
import FormLang.Architecture.ServiceResidentRepeatBill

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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}

private theorem settledAll {P es xs} (p : Packet.Each P es xs) : es.take xs.length = es := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.length_cons, List.take_succ_cons, ih]

/-- Service accounting covers only entries settled before the sweep ended or faulted. -/
theorem Replay.charge (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    counter last = counter (machine s) + (((play (snapshot i count bank) b).entries.take xs.length).filterMap ServiceResidentCalls.work).length ∧
    service = ((((play (snapshot i count bank) b).entries.take xs.length).filterMap ServiceResidentCalls.work).map ServiceResident.price).sum ∧
    service ≤ 100*(((play (snapshot i count bank) b).entries.take xs.length).map Entry.charge).sum + 4217*(((play (snapshot i count bank) b).entries.take xs.length).filterMap ServiceResidentCalls.work).length := by
  rcases p with done | stopped
  · rw [settledAll done.path.steps.price.1]
    obtain ⟨ticks, price, bound, _⟩ := done.invoice read
    exact ⟨ticks, price, bound⟩
  · have measured := stopped.path.measured stopped.metered
    refine ⟨?_, stopped.path.invoice.1, measured.ticks⟩
    rw [measured.count, read.timer]

#print axioms Replay.charge
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
