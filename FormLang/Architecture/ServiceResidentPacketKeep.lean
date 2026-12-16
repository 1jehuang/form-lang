import FormLang.Architecture.ServiceResidentPacketDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

theorem Code.keep {m m' : Prime.Mem} (c : Code m)
    (keep : ∀ a, 0x11e000 ≤ a → a < 0x11ecef → m' a = m a) : Code m' := by
  intro a n lo hi
  refine Eq.trans ?_ (c a n lo hi)
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [keep _ (by omega) (by omega)]

theorem Code.frame {x y : XSt} (c : Code x.m.mem) (a : Scheduler.Frame x y) : Code y.m.mem := by
  apply c.keep
  intro p lo hi
  exact a.keep p (by unfold Scheduler.GP; omega) (by unfold Scheduler.Private; omega)

theorem Code.delivered {ram f nonce n s t fs} {x : XSt} {e y k}
    (text : Code x.m.mem) (d : Controller.Delivery ram f nonce n s t fs x e y k) :
    Code (Controller.complete y e.frame.owner).m.mem := by
  apply Code.frame _ (Scheduler.advance_frame (Controller.publish y e.frame.owner))
  apply text.keep
  intro a lo _
  exact (d.output.frame a (by omega)).trans
    ((d.clearSlot.keep.frame a (by omega)).trans (d.post.slots a (by omega)))

theorem Code.intake {h s b} {x : XSt} (text : Code x.m.mem)
    (ok : Sys.KResident.Batch.Valid h s b) (hi : s.cursor < 16) (empty : Intake.Pending x []) :
    Code (Controller.intake x b).m.mem := by
  apply Code.frame _ (Scheduler.activate_frame (Intake.receive x b) b.mask)
  apply text.keep
  intro a lo _
  exact (Intake.load ok hi empty).2.2 a (by omega)

#print axioms Code.keep
#print axioms Code.frame
#print axioms Code.delivered
#print axioms Code.intake
end FormLang.Architecture.ServiceResidentWitnessElf.Packet
