import FormLang.Architecture.ServiceResidentFulfillMarker
import FormLang.Architecture.ServiceResidentFulfillIdle
import FormLang.Architecture.ServiceResidentFulfillPick
import FormLang.Architecture.ServiceResidentFulfillReturn

namespace FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
open Sys.KResident (Dialogue play readBatch readBatch_iff readHeader readHeader_iff bank)
open Sys.KServiceSession (Frame)
open Sys.KService (Bank)
open ServiceResident.Grant (Verified offered)
open Sys.KResident.Review (Book Exchange view)
open ServiceResident.Raw (Follows)
open Traffic (Op Walk Poll schedule stream send receive exchange advance rounds)
open Circulate (BatchRun Chain)
open Roundtrip (Ready Admit Arrive)
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d tail : Status} {irq : Mask.Supply} {q : List Pulse}
variable {g h : Header} {b : Batch} {s y v t : S} {i j k l m n r lo hi : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result} {p a : Port} {z : Scrub.S}
variable {u w : Sys.KResident.State} {input output : List UInt8} {bs : List Batch} {es : List Entry}
variable {old fresh : Book} {visits : List Exchange}
variable {tape : Sys.KResident.Stream.Trace} {ops front rest : List Op}

/-- At the same NEXT instruction, a supplied writer and two successful
mask polls rule out both kinds of blocked reader. A nonzero selection
still has to be reconciled with the bytes of the *actual* intake. -/
theorem route (ready : Ready ram x h p) (leg : Turn ram x h f st d irq p rows k m dst)
    (a : Supply st d irq p.io.reads p.io.rx (advance p.count ++ front) j)
    (mask : ∀ {s}, Roundtrip.Waiting ram x h p s → Supply st d irq s.reads s.rx front j →
      Input st d irq s n ops j) :
    (n = 0 ∧ (ops = send (Sys.KResident.done p.count) →
      ∃ t z, dst = .exit true t z ∧ t.reads = j)) ∨
    ∃ s, n ≠ 0 ∧ s.bp = n ∧ Supply st d irq s.reads s.rx ops j ∧
      ((∃ k y v, Refill.Start ram x h p.index p.count p.bank s ∧ Submit.Rejected ram x h st d s k y v) ∨
       ∃ b k m i y v out, Admit x st d irq p k m s ∧
         BatchRun ram x h f p.index p.count p.bank s st d b i y v rows out ∧
         Arrive ram x h p rows out dst) := by
  have read {k s} (sent : Roundtrip.Write x p st d k (.send s)) :
      Mask.Start x s ∧ Input st d irq s n ops j := by
    obtain ⟨_,eq,wait,more⟩ := written ready a sent
    cases eq
    exact ⟨wait.ready.start, mask wait more⟩
  have pick {k m s} (ad : Admit x st d irq p k m s) :
      n ≠ 0 ∧ s.bp = n ∧ Supply st d irq s.reads s.rx ops j := by
    cases ad with
    | search sent selected nz =>
      obtain ⟨supply,bp,eq⟩ := (read sent).2.picked selected
      exact ⟨eq ▸ nz, bp, supply⟩
  cases leg with
  | broken failed => obtain ⟨_,eq,_⟩ := written ready a failed; cases eq
  | quiet sent idle =>
    obtain ⟨start,supply⟩ := read sent
    exact ((supply.awake start).1 idle).elim
  | parked sent miss =>
    obtain ⟨start,supply⟩ := read sent
    exact ((supply.awake start).2 ⟨_,_,miss⟩).elim
  | stop sent dec ret =>
    obtain ⟨zero,good⟩ := (read sent).2.returned dec ret
    refine .inl ⟨zero,fun bytes => ?_⟩
    obtain ⟨ax,count⟩ := good bytes
    rw [decide_eq_true ax]
    exact ⟨_,_,rfl,count⟩
  | declined ad r =>
    obtain ⟨nz,bp,rest⟩ := pick ad
    cases r with
    | abort start bad => exact .inr ⟨_,nz,bp,rest,.inl ⟨_,_,_,start,bad⟩⟩
  | served ad r last =>
    obtain ⟨nz,bp,rest⟩ := pick ad
    exact .inr ⟨_,nz,bp,rest,.inr ⟨_,_,_,_,_,_,_,ad,r,last⟩⟩

#print axioms route

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
