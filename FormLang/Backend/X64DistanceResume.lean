import FormLang.Sys.KDistance
import FormLang.Backend.X64GuestResume

/-!
# Exact Hamming results across preemption

Physical memory outside live input words may change between steps. The
handler must meet `ResumeAt` each time. This is not an IDT, scheduling,
timing or instruction-fetch theorem. We count guest body instructions only.
-/
namespace FormLang.Backend.X64.Guest.DistanceResume
open Sys KDistance KBootPages Placement PairedService

/-- Every completed interrupted trace returns the exact natural-number
answer (not just its low byte), with no loss of input words. -/
theorem result {j : Job} {b t owner epoch x y k}
    (h : Input b t (request owner epoch j)) (e : Low.Entry b t (request owner epoch j) x)
    (r : Resume.Trace t (request owner epoch j).code.length 0 x Low.stop y k) :
    y.r 8 = 1 ∧ y.r 9 = distance j ∧ k ≤ 95 * (8 * j.left.length) + 60 ∧
    ∀ i, i < (request owner epoch j).code.length →
      y.m.mem (dataPA t + 24 + 8*i) = entry b (root t + 4) (3+i) := by
  obtain ⟨⟨u,path,post,same⟩,_⟩ := Resume.every_return h e r
  obtain ⟨answer,_,cost⟩ := returned h e path
  have status := same.reg 8 (by change 8 ∈ Resume.live 68; decide)
  have value := same.reg 9 (by change 9 ∈ Resume.live 68; decide)
  rcases post.canonical with ⟨zero,_⟩ | ⟨one,small⟩
  · simp [Low.reply, zero] at answer
  simp only [Low.reply, one, ite_true, KService.Response.result.injEq] at answer
  have exactValue := congrArg UInt8.toNat answer
  rw [no_wrap,UInt8.toNat_ofNat',Nat.mod_eq_of_lt small] at exactValue
  refine ⟨status.symm.trans one,value.symm.trans exactValue,cost,?_⟩
  intro i hi
  rw [← same.words i hi,post.mem,e.payload i hi]

/-- Independent jobs with the same two byte strings can differ in tenant,
epoch, accepted image and interrupt schedules. Compare actual register values. -/
theorem isolated {j : Job} {b t a d x y k b' t' a' d' x' y' k'}
    (h : Input b t (request a d j)) (e : Low.Entry b t (request a d j) x)
    (r : Resume.Trace t (request a d j).code.length 0 x Low.stop y k)
    (h' : Input b' t' (request a' d' j)) (e' : Low.Entry b' t' (request a' d' j) x')
    (r' : Resume.Trace t' (request a' d' j).code.length 0 x' Low.stop y' k') :
    y.r 8 = y'.r 8 ∧ y.r 9 = y'.r 9 := by
  obtain ⟨a1,a2,_⟩ := result h e r
  obtain ⟨b1,b2,_⟩ := result h' e' r'
  exact ⟨a1.trans b1.symm,a2.trans b2.symm⟩

/-- A finite interruption prefix can still complete within the same budget
if the scheduler resumes it and lets the remaining instructions run. -/
theorem remaining {j : Job} {b t a d x y k p}
    (h : Input b t (request a d j)) (e : Low.Entry b t (request a d j) x)
    (r : Resume.Trace t (request a d j).code.length 0 x p y k) :
    ∃ z n, XSteps guestProgram p y Low.stop z n ∧ k+n ≤ 95 * (8*j.left.length) + 60 ∧
      Low.reply z = .result (UInt8.ofNat (distance j)) := by
  obtain ⟨_,_,z,n,_,_,_,post,run,_,answer⟩ := Resume.simulation h e r
  refine ⟨z,n,run,?_,?_⟩
  · simpa only [request,KBitset.request,KBitset.encode,List.length_map,KDistance.cost] using post.bound
  · simpa only [request,KBitset.request,exact_distance,Option.elim] using answer

end FormLang.Backend.X64.Guest.DistanceResume
