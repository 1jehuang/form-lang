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
/-- Extract only the live scrub machine. The underlying XSt in the
return phase is the input to erasure, not the state at OUT. -/
def cleaner (x : XSt) : Done.State → Option Scrub.S
  | .before v => (v.cleaned x).map Prod.snd
  | .active _ => none
  | .scrub _ z => some z

def CleanCPU (ok : Bool) (z : Scrub.S) :=
  z.out = some (0xf4,Scrub.codeFor ok) ∧ z.zf = true ∧ z.df = false ∧ z.ie = false ∧
    ∀ i, i < 16 → z.r i = if i = 0 then Scrub.codeFor ok else if i = 4 then 0x11b020 else 0

/-- A returned status at an actual pulse prefix, including greeting,
nonce and header refusals, STOP, mask failures and packet failures. -/
structure Released (x : XSt) (q : List Pulse) (u : Done.State) : Prop where
  control : ∃ z ok, cleaner x u = some z ∧ CleanCPU ok z ∧
    Done.Bus.output x u = some (0xf4,Scrub.codeFor ok)
  exterior : Done.Bus.memory u = wipe resident (Nonce.Shared.traffic x q).1
  cleared : Cleared (Done.Bus.memory u)

#print axioms cleaner
#print axioms CleanCPU
#print axioms Released

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
