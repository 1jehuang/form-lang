import FormLang.Architecture.ServiceResidentFulfillRoute
import FormLang.Architecture.ServiceResidentFulfillIdentify
import FormLang.Architecture.ServiceResidentFulfillHandoff
import FormLang.Architecture.ServiceResidentFulfillRefuse
import FormLang.Architecture.ServiceResidentFulfillCurrent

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

theorem finish (ready : Ready ram x h p) (leg : Turn ram x h f st d irq p rows k m dst)
    (here : Current p u)
    (a : Supply st d irq p.io.reads p.io.rx (advance p.count ++ rounds h u []) j) :
    ∃ t z, dst = .exit true t z ∧ t.reads = j := by
  rcases route ready leg a (fun _ next => stop next) with ⟨_,endAt⟩ | ⟨_,nz,_⟩
  · apply endAt
    rw [here.count]
  · exact (nz rfl).elim

/-- Paid or skipped service: the resident accepts exactly the scheduled
packet rows; no refusal or overflow can be interposed before the next port. -/
theorem next (ready : Ready ram x h p) (leg : Turn ram x h f st d irq p rows k m dst)
    (here : Current p u) (ok : b.Valid h u)
    (a : Supply st d irq p.io.reads p.io.rx (advance p.count ++ rounds h u (b :: bs)) j) :
    ∃ q, dst = .next q ∧ Current q (play u b).after ∧
      Supply st d irq q.io.reads q.io.rx (advance q.count ++ rounds h (play u b).after bs) j := by
  rcases route ready leg a (fun wait rest => request ok wait.enabled rest) with
    ⟨zero,_⟩ | ⟨s,_,bp,tail,arrive⟩
  · exact (ok.nonempty zero).elim
  unfold following at tail
  obtain ⟨_,want,more⟩ := packet ok bp tail
  rcases arrive with ⟨_,_,_,start,bad⟩ | ⟨c,_,_,_,_,_,out,ad,run,last⟩
  · exact (no_reject start want bad).elim
  obtain ⟨same,reads,rx⟩ := identify run.loaded want
  subst c
  rw [← reads, ← rx] at more
  obtain ⟨l,code,io,eq,rest⟩ := batch run here.index here.count here.held ok more
  subst out
  cases last with
  | drained hist live =>
    have current := here.next (.served ad run (.drained hist live)) run
    refine ⟨_,rfl,current,?_⟩
    rw [current.count]
    exact rest

#print axioms finish
#print axioms next

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
