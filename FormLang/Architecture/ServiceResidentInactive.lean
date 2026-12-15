import FormLang.Architecture.ServiceResidentLoop

/-! In addition to cleanliness at controller boundaries, derive the inactive
peer token on any raw delivery, scheduler sweep or partial loop. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Controller
open Backend.X64 Sys.KResident

theorem Delivery.idle {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) : y.m.mem 0x113000 = 0 :=
  (d.path.fresh (d.before.pending.rows e.frame (.head _)).owner d.before.fresh).idle

private theorem scheduled {x y} (frame : Scheduler.Frame x y) :
    y.m.mem 0x113000 = x.m.mem 0x113000 :=
  frame.keep _ (by unfold Scheduler.GP; decide) (by unfold Scheduler.Private; decide)

theorem Delivery.complete_idle {ram f nonce n s t fs x e y k}
    (d : Delivery ram f nonce n s t fs x e y k) :
    (complete y e.frame.owner).m.mem 0x113000 = 0 :=
  (scheduled (Scheduler.advance_frame _)).trans ((d.output.frame _ (by decide)).trans
    ((d.clearSlot.keep.frame _ (.inl (by decide))).trans d.idle))

theorem Sweep.idle {ram f nonce last x cs es z ops a k}
    (run : Sweep ram f nonce last x cs es z ops a k) (off : x.m.mem 0x113000 = 0) :
    z.m.mem 0x113000 = 0 := by
  induction run with
  | stop _ miss => exact (scheduled miss.call.frame).trans off
  | step _ pick _ d _ ih => exact ih (d.complete_idle)

theorem TurnRun.idle {ram f h s x b r y k}
    (run : TurnRun ram f h s x b r y k) (off : x.m.mem 0x113000 = 0) :
    y.m.mem 0x113000 = 0 := by
  have mem := (Intake.load run.valid run.cursor run.before.pending).2.2
  exact run.path.steps.idle ((scheduled (Scheduler.activate_frame _ _)).trans
    ((mem _ (.inl (by decide))).trans off))

theorem Loop.idle {ram f h s x bs rs es z ops a k}
    (run : Loop ram f h s x bs rs es z ops a k) (off : x.m.mem 0x113000 = 0) :
    z.m.mem 0x113000 = 0 := by
  induction run with
  | stop => exact off
  | turn first _ ih => exact ih (first.idle off)

#print axioms Delivery.idle
#print axioms Sweep.idle
#print axioms Loop.idle
end FormLang.Architecture.ServiceResidentWitnessElf.Controller
