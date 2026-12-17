import FormLang.Architecture.ServiceResidentCirculateBoundary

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

theorem Boundary.issue (p : Boundary ram origin h n s (e::es) x)
    (step : Sys.KServiceSession.Step s e.frame e.response t) (number : e.number = n+1)
    (balance : e.post = t e.frame.owner) (gate : ∃ g, Gate.Accepted g x e.frame.owner)
    (room : n+1 < 2^64) (f : Controller.Inputs) :
    ∃ a : Report, Work ram f h.nonce n x e a ∧ a.before = s ∧ a.after = t ∧
      a.pending = es.map Entry.frame := by
  obtain ⟨g, hit⟩ := gate
  obtain ⟨_, _, delivered⟩ := Controller.deliver (e := e) (fs := es.map Entry.frame) p.live
    hit.cleared.2.2.2.1 step number (number.symm ▸ room) balance f
  have issued : Issue.At ram f h.nonce x e :=
    ⟨⟨p.armed.code, ⟨g, hit⟩, ⟨_, _, _, _, _, _, delivered⟩⟩, p.words⟩
  obtain ⟨_, checked⟩ := issued.1.checked
  obtain ⟨_, _, _, settled⟩ := Issue.settle issued checked delivered
  obtain ⟨_, _, work⟩ := Resume.settle settled hit p.object p.ports p.clean
  exact ⟨_, work, rfl, rfl, rfl⟩

#print axioms Boundary.issue

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
