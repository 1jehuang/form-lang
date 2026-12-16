import FormLang.Architecture.ServiceResidentSubmitFrame
import FormLang.Architecture.ServiceResidentInterleaveFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Nonce.Shared (backing fill blend)
open Enroll.Fabric (overlay)
open BootByteWalk (Bytes)

private theorem image_keep {st d n s t} (p : Trail st d n s t) (i : Nat)
    (outside : ¬ Written i) : Prime.image t.base.m.mem i = Prime.image s.base.m.mem i := by
  have away : Away (i - i % 8) := by
    unfold Written Scanned at outside
    unfold Away
    omega
  unfold Prime.image
  rw [p.keep _ away]

theorem Trail.fixed {x st d n s t} (p : Trail st d n s t) (a : Enroll.Fabric.Fixed x s) :
    Enroll.Fabric.Fixed x t := by
  intro i outside
  exact (image_keep p i outside).trans (a i outside)

theorem Trail.exterior {st d n s t} (p : Trail st d n s t) :
    ∀ i, ¬ServiceResidentDma.reserved i → Prime.image t.base.m.mem i = Prime.image s.base.m.mem i := by
  intro i off
  exact image_keep p i (fun h => off (safe_write h).1)

#print axioms Trail.fixed
#print axioms Trail.exterior

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
