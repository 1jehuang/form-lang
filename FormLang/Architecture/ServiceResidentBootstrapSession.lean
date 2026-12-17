import FormLang.Architecture.ServiceResidentBootstrapBatch
import FormLang.Architecture.ServiceResidentBootstrapSplice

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

private theorem atTurn {p k m} (r : Turn ram x h f st d irq p rows k m dst)
    {u : Bank} (same : ∀ i, i < 16 → p.bank i = u i) {i : Nat} {e}
    (hit : (rows.map Row.entry)[i]? = some e) :
    ∃ row, Occurrence ram x h f st d p.count u (rows.map Row.entry) i e row := by
  cases r with
  | served _ run _ => exact atBatch run same hit
  | _ => simp at hit

theorem atSession {p} (r : Session ram x h f st d irq p xs dst)
    {u : Bank} (same : ∀ i, i < 16 → p.bank i = u i) {i : Nat} {e}
    (hit : (records xs)[i]? = some e) :
    ∃ row, Occurrence ram x h f st d p.count u (records xs) i e row := by
  induction r generalizing u i with
  | nil => simp [records] at hit
  | last _ turn _ =>
    simp only [records, List.flatMap_cons, List.flatMap_nil, List.append_nil, Leg.entries] at hit ⊢
    exact atTurn turn same hit
  | @more p rows k m q xs dst _ turn _ ih =>
    change ((rows.map Row.entry) ++ records xs)[i]? = some e at hit
    by_cases lt : i < (rows.map Row.entry).length
    · rw [List.getElem?_append_left lt] at hit
      obtain ⟨row, o⟩ := atTurn turn same hit
      exact ⟨row, o.left lt (records xs)⟩
    · have le := Nat.le_of_not_gt lt
      rw [List.getElem?_append_right le] at hit
      obtain ⟨t, hist, next⟩ := turn.history same
      obtain ⟨count, agree⟩ := next q rfl
      obtain ⟨row, o⟩ := ih agree hit
      rw [← count] at hist
      have joined := o.right hist
      rw [Nat.add_sub_of_le le] at joined
      exact ⟨row, joined⟩

#print axioms atSession

end FormLang.Architecture.ServiceResidentWitnessElf.Bootstrap
