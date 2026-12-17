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
open Sys.KResident (owned observation)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}

/-- Fixed 64-bit resident projection, including a final refused transmission.
This does not cover timing, serial output, traffic, or hardware or C reachability. -/
theorem BatchRun.isolated (p : BatchRun ram origin h f i count bank s u w b j y v rows out)
    {q : Nat} (lt : q < 16) (d : Nat) {n t fs m2 u2} (ref : History n t fs m2 u2)
    (initial : bank q = t q)
    (same : (owned q ((rows.map Row.entry).take d)).map Entry.frame =
      (owned q fs).map Entry.frame) :
    ∃ a, History count (Sys.KResident.bank (Repeat.snapshot i count bank).accounts)
      ((rows.map Row.entry).take d) (count + ((rows.map Row.entry).take d).length) a ∧
      observation q ((rows.map Row.entry).take d) a = observation q fs u2 := by
  obtain ⟨_, hist, _⟩ := p.path.debits
  rw [← List.take_append_drop d (rows.map Row.entry)] at hist
  obtain ⟨a, pre, _⟩ := hist.split
  exact ⟨a, pre, pre.noninterference ref ((Repeat.account i count bank lt).trans initial) same⟩

#print axioms BatchRun.isolated

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
