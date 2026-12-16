import FormLang.Architecture.ServiceResidentMaskFrame
import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResidentEnrollProtected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- The first mask may overwrite scratch words without reinstalling the controller. -/
theorem live {ram x h} {s v : S} (a : Enroll.Installed ram x h s)
    (m : Keeps s.base v.base) (sp : v.sp = 0x11af90) :
    Controller.Live ram h.nonce 0 (bank h.accounts) [] (machine v) ∧
    Scheduler.Table (machine v) (Sys.Kernel.rec 15) 0 ∧
    ServicePilotRecurring.counter (machine v) = 0 ∧ Prologue.Saved x (machine v) ∧
    Controller.CleanStage (machine v) := by
  have keep (p : Nat) (out : Away p) : (machine v).m.mem p = (machine s).m.mem p := m p out
  have stack : (machine v).r RSP = 0x11af90 := sp
  have l := a.ready
  refine ⟨⟨stack, l.ready.transport (stack.trans l.sp.symm) ?_, l.held.transport ?_,
    l.pending.transport ?_, (keep _ (by unfold Away; decide)).trans l.seq,
    (keep _ (by unfold Away; decide)).trans l.boot, l.fresh.transport ?_⟩,
    a.ring.transport ?_, (keep 0x117018 (by unfold Away; decide)).trans a.zero,
    a.saved.transport ?_, ?_⟩
  · exact fun p hi => keep p (by unfold Away; omega)
  · exact fun p lo hi => keep p (by unfold Away; omega)
  · exact fun p lo hi => keep p (by unfold Away; omega)
  · exact fun p region => keep p (by unfold Away; omega)
  · exact fun p gp => keep p (by unfold Scheduler.GP at gp; unfold Away; omega)
  · exact fun p lo hi => keep p (by unfold Away; omega)
  · intro p lo hi
    rw [← a.safe.2 p lo hi, Scrub.Low.byte, Scrub.Low.byte, keep _ (by unfold Away cell; omega)]

#print axioms live
end FormLang.Architecture.ServiceResidentWitnessElf.Mask
