import FormLang.Architecture.ServiceResidentBootstrapIndex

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
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}

theorem atBatch {idx bank} (r : BatchRun ram x h f idx n bank s st d b j y v rows out)
    {u : Bank} (same : ∀ i, i < 16 → bank i = u i) {i : Nat} {e}
    (hit : (rows.map Row.entry)[i]? = some e) :
    ∃ row, Occurrence ram x h f st d n u (rows.map Row.entry) i e row := by
  rw [List.getElem?_map] at hit
  obtain ⟨row, ix, recEq⟩ := Option.map_eq_some_iff.mp hit
  obtain ⟨t, a⟩ := (r.path.atIndex ix).2
  have src := a.source
  subst t
  refine ⟨row, recEq, ⟨_, a⟩, ?_⟩
  have hist := (r.path.atBank ix).1
  have pref := congrArg (List.take i) r.path.prefix.1
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp ix
  rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt lt)] at pref
  rw [← pref] at hist
  exact Roundtrip.rebase hist
    (fun e he => (Roundtrip.enabled r e (List.mem_of_mem_take he)).1)
    (fun k hk => (Repeat.account idx n bank hk).trans (same k hk))

#print axioms atBatch

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
