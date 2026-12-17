import FormLang.Architecture.ServiceResidentRefusalTail
import FormLang.Architecture.ServiceResidentRefusalNoWrite

namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open ServiceResident.Abort (fail)

variable {origin v ie st d i r out n left x j l sent b}

private theorem pending {s : Enroll.S} {k : Nat} (h : Mask.Trail st d k s b) (pos : 0 < k) :
    s.pc ≠ 0x1003da := by
  cases k with
  | zero => omega
  | succ k => have := h.1.lo; omega

/-- A cut in the common failure path. The first 11 instructions do not
modify the wire-failure RAM. The next 20523 start with exactly that RAM. -/
theorem Recovery.reached (a : Recovery origin x st d j l sent b)
    (p : Cut origin v ie st d i r out n left (.fault j l sent ⟨0x11e77c,x⟩) ⟨j,l,sent,x⟩)
    (code : Code x.m.mem) (k : Nat) (le : k ≤ 20534) :
    Reached origin v ie st d i r out (n+k) (20534-k) := by
  by_cases wipe : 11 ≤ k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le wipe
    exact a.scrub_cut p k (by omega)
  by_cases ret : 2 ≤ k
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ret
    obtain ⟨t,path,last,reads,rx,output,replay⟩ := a.return_at ie k (by omega)
    have live := pending last (by omega)
    simp only [Done.hand,ite_eq_right live] at replay
    refine p.extend (z := .post (.active t)) (y := Enroll.machine t) ?_
      (return_mem code path (by omega)) trivial replay
    simp only [view,reads,rx,output]
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact p.extend (z := .fault j l sent ⟨0x11e77c,x⟩) (y := x) rfl rfl trivial
      (fun _ _ _ => rfl)
  · have mov := Reclaim.fire (x := x) (Reclaim.at_11e77c (Reclaim.attached code))
      (by decide) trivial
    exact p.extend (z := .fault j l sent ⟨0x11e77f,fail x⟩) (y := fail x) rfl rfl trivial
      (fun u w g => back mov origin ie u w g j l sent)

#print axioms Recovery.reached

end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
