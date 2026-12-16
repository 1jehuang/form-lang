import FormLang.Architecture.ServiceResidentGateKeep
import FormLang.Architecture.ServiceResidentLoop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

private theorem Text.keepGuard {m m' : Prime.Mem} (text : Text m)
    (keep : ∀ a, 0x11e550 ≤ a → a < 0x11e550 + 93 → m' a = m a) : Text m' := by
  refine ⟨Eq.trans ?_ text.body⟩
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [keep _ (by omega) (by omega)]

theorem Text.delivered {ram f nonce n s t fs} {x : XSt} {e y k}
    (text : Text x.m.mem) (d : Controller.Delivery ram f nonce n s t fs x e y k) :
    Text (Controller.complete y e.frame.owner).m.mem := by
  apply Text.frame _ (Scheduler.advance_frame (Controller.publish y e.frame.owner))
  apply text.keepGuard
  intro a lo _
  exact (d.output.frame a (by omega)).trans
    ((d.clearSlot.keep.frame a (by omega)).trans (d.post.slots a (by omega)))

theorem Text.intake {h s b} {x : XSt} (text : Text x.m.mem)
    (ok : Sys.KResident.Batch.Valid h s b) (hi : s.cursor < 16) (empty : Intake.Pending x []) :
    Text (Controller.intake x b).m.mem := by
  apply Text.frame _ (Scheduler.activate_frame (Intake.receive x b) b.mask)
  apply text.keepGuard
  intro a lo _
  exact (Intake.load ok hi empty).2.2 a (by omega)

#print axioms Text.delivered
#print axioms Text.intake
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
