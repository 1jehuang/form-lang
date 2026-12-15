import FormLang.Architecture.ServiceResidentAbortMask
import FormLang.Architecture.ServiceResidentAbortSpill
import FormLang.Architecture.ServiceResidentSweepCut
import FormLang.Architecture.ServiceResidentLoop

/-! R14D carries the result of the accepted mask test until the first
failed echo. The next successful probe re-enters at 0x11e541: it does
not re-seed the register. Use each native call and RET, not a fresh
controller entry or an assumed value at publication. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Through Delivery publish)

/-- The shared intake uses the valid-mask specialization of the MOV. -/
theorem initial {h s b} (ok : Batch.Valid h s b) (x : XSt) :
    Controller.intake x b =
      (((Scheduler.mark (Intake.receive x b) b.mask).set 13 b.mask).set 14 (seed h.enabled b.mask)) := by
  rw [zero ok]; rfl

private theorem probe {w u m c} (p : Scheduler.Pick w u m c) (sp : u.r RSP = 0x11af90) :
    u.r 14 = w.r 14 := by
  have h := (Scheduler.enteredWithFlag .probe (p.frame.sp.symm.trans sp)).2
  obtain ⟨z,r,_,_,rfl⟩ := p.call
  obtain ⟨_,y,native,_,rfl⟩ := r.path
  exact (native.preserved 14 (by decide)).trans h

private theorem posted {ram f nonce n s t fs w u e v k m c}
    (p : Scheduler.Pick w u m c) (d : Delivery ram f nonce n s t fs u e v k) :
    (publish v e.frame.owner).r 14 = w.r 14 := by
  unfold publish
  rw [Publish.regs, d.clearSlot.keep.regs 14, d.path.failureReg, probe p d.before.sp]

private theorem unchanged {ram f nonce rest x cs es y k}
    (path : Through ram f nonce rest x cs es y k) : y.r 14 = x.r 14 := by
  induction path with
  | nil => rfl
  | cons _ p _ d _ ih =>
    rw [ih,Controller.complete,Scheduler.advance,set_r,ite_eq_right (by decide),posted p d]

theorem flag {ram f h s b x rest cs es w j m c n before after fs u e v k}
    (ok : Batch.Valid h s b)
    (path : Through ram f h.nonce rest (Controller.intake x b) cs es w j)
    (p : Scheduler.Pick w u m c) (d : Delivery ram f h.nonce n before after fs u e v k) :
    (publish v e.frame.owner).r 14 = seed h.enabled b.mask := by
  rw [posted p d,unchanged path,initial ok]
  rfl

/-- After the empty native probe the NEXT writer reloads ECX from its
spill, not from an assumed failure flag. Neither marker loop decrements ECX. -/
private theorem swept {ram f nonce last x cs es y log a k}
    (run : Controller.Sweep ram f nonce last x cs es y log a k) (sp : y.r RSP = 0x11af90) :
    y.m.mem 0x11af98 % 2^32 = x.r 14 % 2^32 := by
  induction run with
  | stop _ miss => exact spill miss (miss.call.frame.sp.symm.trans sp)
  | step _ p _ d _ ih =>
    rw [ih sp, Controller.complete, Scheduler.advance, set_r, ite_eq_right (by decide), posted p d]

theorem reload {ram f h s x b r y k} (run : Controller.TurnRun ram f h s x b r y k) :
    y.m.mem (y.r RSP + 8) % 2^32 = 0 := by
  have sp := run.path.live.sp
  rw [sp, show 0x11af90 + 8 = (0x11af98 : Nat) by decide, swept run.path.steps sp,
    initial run.valid, zero run.valid]
  rfl

#print axioms reload
#print axioms initial
#print axioms flag
end FormLang.Architecture.ServiceResident.Abort
