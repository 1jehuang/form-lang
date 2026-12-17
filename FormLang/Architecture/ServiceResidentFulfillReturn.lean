import FormLang.Architecture.ServiceResidentFulfillMask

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

theorem Input.returned (inlet : Input st d irq s n ops j)
    (read : Renew.Decision x i st d irq s m t) (ret : t.pc = 0x1003da) :
    n = 0 ∧ (ops = send (Sys.KResident.done i) → t.ax = 1 ∧ t.reads = j) := by
  obtain ⟨lo, hi, pair, seen, _, supply⟩ := inlet
  cases read with
  | refused why _ _ =>
    cases why.1 with
    | low bad _ => cases (seen.low.unique bad).2
    | high low bad _ =>
      have eq := (seen.low.unique low).1
      subst lo
      cases (seen.high.unique bad).2
    | denied _ _ bad _ => exact False.elim (bad seen.ok)
  | search _ _ pc => cases ret.symm.trans pc
  | stop choice walk reply _ =>
    refine ⟨pair.symm.trans reply.zeroMask, ?_⟩
    intro done
    subst ops
    have low := (seen.low.unique choice.polls.low).1
    subst lo
    have high := (seen.high.unique choice.polls.high).1
    subst hi
    obtain ⟨cursor, ok, _⟩ := walk.unique supply.poll
    exact ⟨by rw [reply.result, ite_eq_left ok], reply.cursor.trans cursor⟩

#print axioms Input.returned

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
