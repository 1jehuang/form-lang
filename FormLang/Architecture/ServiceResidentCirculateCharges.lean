import FormLang.Architecture.ServiceResidentCirculateBatch
import FormLang.Architecture.ServiceResidentCirculateDebit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}

theorem BatchRun.charges (p : BatchRun ram origin h f i count bank s u w b j y v rows out)
    {idx cpu dst} (endAt : out = .next idx cpu dst) {o : Nat} (ho : o < 16) :
    let es := rows.map Row.entry
    let now := Admission.account Admission.bankLayout cpu o
    now.fuel + ((Sys.KResident.owned o es).map Entry.charge).sum = (bank o).fuel ∧
    now.epoch = (bank o).epoch +
      ((Sys.KResident.owned o es).map fun e => Sys.KServiceLedger.tickets e.response).sum := by
  obtain ⟨t, hist, next⟩ := p.path.debits
  have held := (next idx cpu dst endAt).1.live.held o ho
  have result := hist.accounting o
  rw [Repeat.account i count bank ho, ← held] at result
  exact result

#print axioms BatchRun.charges

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
