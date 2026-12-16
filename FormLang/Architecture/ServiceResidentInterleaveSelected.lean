import FormLang.Architecture.ServiceResidentInterleaveFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Exterior writes preserve both packed bytes of the selected mask. -/
theorem selected_overlay {d s t} (sel : Mask.Selected d s t) (m : Bytes) :
    Mask.Selected d (overlay m s) (overlay m t) := by
  refine ⟨sel.pc, sel.subset, sel.stack, sel.bp, sel.r13, sel.r15, sel.cx, ?_, sel.count⟩
  change Enroll.maskAt (overlay m t).base.m.mem 0x11afce = Mask.pair d s
  rw [← sel.scratch]
  simp only [Enroll.maskAt, overlay, backing, Nonce.Shared.image, blend]
  rw [ite_eq_left (by decide), ite_eq_left (by decide)]

#print axioms selected_overlay

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
