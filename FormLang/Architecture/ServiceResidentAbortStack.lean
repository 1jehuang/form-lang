import FormLang.Architecture.ServiceResidentLoop
import FormLang.Architecture.ServiceResidentDispatchStack
import FormLang.Architecture.ServiceResidentSweepCut

/-! Preserve the caller's stack up to publication without assuming a later sweep step. -/
namespace FormLang.Architecture.ServiceResident.Abort
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Prologue (Saved)

theorem moved {x y origin} (p : Scheduler.Frame x y) (saved : Saved origin x) :
    Saved origin y :=
  saved.transport fun a lo hi => p.keep _ (by unfold Scheduler.GP; omega)
    (by unfold Scheduler.Private; omega)

theorem delivery {ram f nonce n s t fs u e v k origin}
    (d : Controller.Delivery ram f nonce n s t fs u e v k) (saved : Saved origin u) :
    Saved origin (Controller.publish v e.frame.owner) := by
  have hi := (d.before.pending.rows _ (.head _)).owner
  have frame := d.path.saved hi d.before.sp
  apply saved.transport
  intro a low top
  exact (d.output.frame a (by omega)).trans ((d.clearSlot.keep.frame _ (by omega)).trans
    (frame _ (by rw [d.before.sp]; exact low) top))

theorem picked {w u m c origin} (p : Scheduler.Pick w u m c) (saved : Saved origin w) :
    Saved origin u := moved p.frame saved

theorem through {ram f nonce rest x cs es y k origin}
    (p : Controller.Through ram f nonce rest x cs es y k) (saved : Saved origin x) :
    Saved origin y := by
  induction p with
  | nil => exact saved
  | cons _ pick _ d _ ih =>
    exact ih (moved (Scheduler.advance_frame _) (delivery d (picked pick saved)))

theorem intake {ram f h s x b r y k origin}
    (run : Controller.TurnRun ram f h s x b r y k) (saved : Saved origin x) :
    Saved origin (Controller.intake x b) := by
  apply moved (Scheduler.activate_frame _ _)
  have keep := (Intake.load run.valid run.cursor run.before.pending).2.2
  exact saved.transport fun a lo hi => keep _ (by omega)

#print axioms moved
#print axioms delivery
#print axioms picked
#print axioms through
#print axioms intake
end FormLang.Architecture.ServiceResident.Abort
