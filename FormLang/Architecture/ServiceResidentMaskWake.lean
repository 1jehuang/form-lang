import FormLang.Architecture.ServiceResidentMaskCycle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open ServiceResidentIdle

theorem wake {s : S} {f : Supply} (m : Mode (trap s)) (en : Offered f (s.reads-1)) :
    ∃ y : Sys.X86Trap.St, Returned (trap s) y ∧ wakeAt f s = some (restore s y) := by
  obtain ⟨irq,offer,enabled,pending⟩ := en
  have ports := (ServiceResidentImage.parts resident_image).2.2.1
  simp only [ServiceResidentImage.startup, Bool.and_eq_true] at ports
  have w := ServiceResidentIdle.wake Traffic.resident_idle resident_checks.idt ports.1.2
    m enabled pending
  obtain ⟨a,i,k,y,arm,_,_,intr,_,_,_,_,eoi,_,_,_,_,_,_,disarm,ret⟩ := w.path
  refine ⟨y,ret,?_⟩
  subst y
  simp only [wakeAt, offer, Option.bind]
  unfold resume
  simp only [arm, intr, eoi, Option.bind_eq_bind, Option.bind]
  rfl

theorem restore_keep {s : S} {y : Sys.X86Trap.St} (sp : s.sp = 0x11af88)
    (r : Returned (trap s) y) : Keeps s.base (restore s y).base := by
  intro a away
  change (if a % 8 = 0 then y.mem (a/8) else s.base.m.mem a) = _
  split
  · have bounds := away.1
    rw [r.outside (a/8) (by simp only [trap, sp]; omega)]
    change s.base.m.mem (8*(a/8)) = _
    rw [show 8*(a/8) = a by omega]
  · rfl

theorem Path.keep {st d f n s t} (p : Path st d f n s t) : Keeps s.base t.base := by
  induction p with
  | cpu h => exact h.keep
  | irq _ sp _ m _ en run =>
    obtain ⟨y,r,eq⟩ := wake m en
    rw [eq] at run
    cases run
    exact restore_keep sp r
  | join _ _ left right => exact left.thenKeep right

#print axioms wake
#print axioms restore_keep
#print axioms Path.keep

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
