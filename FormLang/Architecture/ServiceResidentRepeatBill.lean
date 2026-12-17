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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt} {control service : Nat}
open ServiceResidentCalls (work)

/-- Fixed 64-bit resident sweep control only, excluding refill and wire time. -/
theorem Played.invoice (p : Played ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    counter last = counter (machine s) + ((play (snapshot i count bank) b).entries.filterMap work).length ∧
    service = (((play (snapshot i count bank) b).entries.filterMap work).map ServiceResident.price).sum ∧
    service ≤ 100*((play (snapshot i count bank) b).entries.map Entry.charge).sum + 4217*((play (snapshot i count bank) b).entries.filterMap work).length ∧
    (∀ q ∈ (play (snapshot i count bank) b).entries.filterMap work, q.code.length ≤ 256) ∧
    control = Scheduler.cost (r.hits ++ [r.last]) + 1 + 18*r.hits.length + Packet.bill (play (snapshot i count bank) b).entries + Issue.bill (play (snapshot i count bank) b).entries xs := by
  obtain ⟨price, size⟩ := p.path.steps.invoice
  refine ⟨?_, price, p.path.billed.ticks, size, p.path.steps.price.2.2⟩
  rw [p.path.billed.count, read.timer]

#print axioms Played.invoice
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
