import FormLang.Architecture.ServiceResidentBootstrapRun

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
open ServiceResidentBus (Pulse ticks)
open Enroll.Fabric (overlay)
open Roundtrip (Result)
/-- A published record can be traced back to the exact live issue, work
and wire exchange. Its input account image agrees with the prefix ledger
on every resident slot; the inaccessible bank tail is irrelevant. -/
structure Occurrence (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (f : Controller.Inputs)
    (st d : Status) (n : Nat) (bank : Bank) (es : List Entry) (i : Nat) (e : Entry)
    (row : Row) : Prop where
  record : row.entry = e
  attempt : ∃ rest, Circulate.Attempt ram x h f st d (n+i) row.report.before rest row
  ledger : ∃ a : Bank, History n bank (es.take i) (n+i) a ∧
    ∀ j, j < 16 → row.report.before j = a j

#print axioms Occurrence

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
