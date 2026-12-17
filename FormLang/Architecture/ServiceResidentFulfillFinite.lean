import FormLang.Architecture.ServiceResidentFulfillStatus
import FormLang.Architecture.ServiceResidentFulfillTransfer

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

private theorem monotone (a : Walk st i ops j true ops) : i ≤ j := by
  obtain ⟨_,env⟩ := Traffic.success_iff.mp a
  exact Nat.le_trans (Nat.le_add_right _ _) (env.progress (Nat.le_refl _)).2.1

/-- This is a finite delivery contract. No line status or interrupt after
the last sample matters. Even inside the interval a wake offer may be
replaced by a different enabled offer; no interrupt identity is needed. -/
theorem Supply.replace {alt : Status} {other : Mask.Supply}
    (a : Supply st d irq i r ops j)
    (status : ∀ k, i ≤ k → k < j → alt k = st k)
    (available : ∀ k, i ≤ k → k < j → Mask.Offered irq k → Mask.Offered other k) :
    Supply alt d other i r ops j := by
  refine ⟨walk_again a.poll status, a.data, ?_⟩
  intro pre byte post k l shape p hit
  subst ops
  obtain ⟨m,front,rest⟩ := a.split
  have start := monotone front.poll
  have bound := monotone rest.poll
  have eq := ((walk_again front.poll (fun t lo hi => status t lo (Nat.lt_of_lt_of_le hi bound))).unique p).1
  subst m
  cases rest.poll with
  | @move _ u _ _ _ _ _ low tail =>
    have stop := monotone tail
    have eq := ((poll_again low (fun t lo hi => status t (Nat.le_trans start lo)
      (Nat.lt_of_lt_of_le hi stop))).unique hit).1
    subst u
    intro t ht
    exact available (k+t) (by omega) (by omega) (a.wake rfl front.poll low t ht)

#print axioms Supply.replace

end FormLang.Architecture.ServiceResidentWitnessElf.Fulfill
