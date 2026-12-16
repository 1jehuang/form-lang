import FormLang.Architecture.ServiceResidentFabricPhase

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

private theorem refusalMapped {st d s} (p : Remaining st d s) (h : s.pc = 0x1003da) :
    Scrub.Mapped (machine s) 0x1003da false 20523 := by
  obtain ⟨k,t,path,done⟩ := p
  cases k with
  | zero =>
    rw [← show s = t from path] at done
    exact (done.resolve_left (by rw [h]; decide)).2
  | succ k =>
    obtain ⟨_,_,e,_⟩ := path
    rw [step, ite_eq_left (show stopped s.pc from .inr h)] at e
    contradiction

theorem hand_reached {x ie st d s} (f : Fixed x s) (p : Remaining st d s) :
    Reached x ie st d (hand ie s) := by
  unfold hand
  split
  · next h =>
      apply Reached.refusal f
      rw [h]
      exact Nonce.Wiping.beginAt ie (refusalMapped p h)
  · next h => exact .header h f p

theorem wiping_next {x ie st d s u v} (f : Fixed x s) (p : Nonce.Wiping (machine s) ie u)
    (r : stepAt x ie st d (.refusal s u) = some v) : Reached x ie st d v := by
  rw [stepAt] at r
  obtain ⟨_,one,rfl⟩ := Option.map_eq_some_iff.mp r
  exact .refusal f (p.next one)

#print axioms hand_reached
#print axioms wiping_next

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
