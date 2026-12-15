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

/-- Recover the untruncated accumulator through the established shifted-body
comparison. Equality of byte receipts alone would not rule out a wrap. -/
private theorem exact_regs {j : Job} {b t owner epoch x u k}
    (h : Input b t (request owner epoch j))
    (post : Low.Post b t (request owner epoch j) x u k) :
    u.r 8 = 1 ∧ u.r 9 = distance j := by
  let p := project b t x
  let env : Env := {wEnv 0 p with sp := p.r RSP, m0 := p.m.mem}
  have a := start_ok h x 0
  have high : Rel env (source b t x) (Low.shifted b t x) := by
    refine ⟨by simp [Low.shifted,env,wEnv],rfl,?_,a.words,a.mem,a.fits,fun _ _ => rfl,a.supervisor⟩
    intro r v hv
    simp [Low.shifted,(homeO_ne hv).2.2.2.2,a.regs r v hv]
  obtain ⟨z,r,eq⟩ := post.compare
  obtain ⟨_,_,_,c,run,g,rep⟩ := guest_refines (E := env) a.load a.span high r
  have l : (request owner epoch j).code.length = (bits j).length := by
    simp [request,KBitset.request,KBitset.encode]
  have size := j.bound
  have count := KBitset.count_span (bits j) (source b t x).mem 0 (base t)
    (by rw [KDistance.cost]; omega) (fun i hi => a.load.own i (l.symm ▸ hi))
  have o := g.output
  rw [a.load.arg,a.load.base,a.load.len,a.load.gas,l] at o
  change KGuest.Output _ (KGuest.interpret _ 0 _ _ _) at o
  rw [count,mismatches,Nat.zero_add] at o
  have status : z.r 8 = u.r 8 := eq 4 8 rfl
  have value : z.r 9 = u.r 9 := eq 5 9 rfl
  rw [← status,← value,rep.reg 4 8 rfl,rep.reg 5 9 rfl]
  exact ⟨o.status,o.result⟩

/-- Every completed interrupted trace returns the exact natural-number
answer (not just its low byte), with no loss of input words. -/
theorem result {j : Job} {b t owner epoch x y k}
    (h : Input b t (request owner epoch j)) (e : Low.Entry b t (request owner epoch j) x)
    (r : Resume.Trace t (request owner epoch j).code.length 0 x Low.stop y k) :
    y.r 8 = 1 ∧ y.r 9 = distance j ∧ k ≤ 95 * (8 * j.left.length) + 60 ∧
    ∀ i, i < (request owner epoch j).code.length →
      y.m.mem (dataPA t + 24 + 8*i) = entry b (root t + 4) (3+i) := by
  obtain ⟨⟨u,path,post,same⟩,_⟩ := Resume.every_return h e r
  obtain ⟨_,_,cost⟩ := returned h e path
  have status := same.reg 8 (by change 8 ∈ Resume.live 68; decide)
  have value := same.reg 9 (by change 9 ∈ Resume.live 68; decide)
  obtain ⟨one,exactValue⟩ := exact_regs h post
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
