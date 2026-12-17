import FormLang.Architecture.ServiceResidentRoundtripSession
import FormLang.Architecture.ServiceResidentRoundtripHistory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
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
open Sys.KResident (owned observation)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {p q : Port} {s t y v : S} {u w : Status} {irq : Mask.Supply}
variable {i j k m n lo : Nat} {b : Batch} {bank : Bank} {ops : List Traffic.Op}
variable {rows : List Row} {out : End}
variable {dst : Result} {ok : Bool} {z : Scrub.S}
variable {xs ys : List Leg} {a : Leg}

/-- In the fixed 64-bit resident projection, equal initial accounts and ordered owner
    frames give equal owner observations at any publication prefix. -/
theorem Session.isolated (r : Session ram origin h f u w irq p xs dst) {owner : Nat}
    (d : Nat) {num t fs endN finalBank} (ref : History num t fs endN finalBank)
    (initial : p.bank owner = t owner)
    (same : (owned owner ((records xs).take d)).map Entry.frame =
      (owned owner fs).map Entry.frame) :
    ∃ acc, History p.count p.bank ((records xs).take d)
      (p.count + ((records xs).take d).length) acc ∧
      observation owner ((records xs).take d) acc = observation owner fs finalBank := by
  obtain ⟨_, hist, _⟩ := r.history (x := p.bank) (fun _ _ => rfl)
  rw [← List.take_append_drop d (records xs)] at hist
  obtain ⟨acc, pre, _⟩ := hist.split
  exact ⟨acc, pre, pre.noninterference ref initial same⟩

#print axioms Session.isolated
end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
