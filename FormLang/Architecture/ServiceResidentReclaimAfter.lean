import FormLang.Architecture.ServiceResidentReclaimObject
import FormLang.Architecture.ServiceResidentReclaimGuest

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

theorem Object.issued {ram f nonce n s t fs x e y w b j} (obj : Object x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) : Object w.m.mem := by
  apply obj.keep
  intro u lo
  exact (a.issue.mirror u (by omega) (by omega)).trans
    (Admission.frame x a.issue.parsed.row.owner u (by omega))

private theorem serviceLow {ram w d decision response b j}
    (p : Issue.Service ram w d decision response b j) (u : Nat) (lo : u < 0x101000) :
    b.m.mem u = w.m.mem u := by
  cases p with
  | reject | cancel => rfl
  | invoke hand inv done =>
    have stack := done.post.stack.lo
    refine Eq.trans (ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)) ?_
    exact (done.post.frame u (by unfold Written; omega)).trans
      ((guest_low u lo inv done).trans (hand.below u (by omega)))

/-- Settlement preserves the reset body in the fixed resident projection. -/
theorem Object.after {ram f nonce n s t fs x e y w b j} (obj : Object x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    Object (Controller.complete b e.frame.owner).m.mem := by
  refine Object.scheduled (x := Controller.publish b e.frame.owner) ?_ (Scheduler.advance_frame _)
  apply (obj.issued a).keep
  intro u lo
  exact (a.output.frame u (by omega)).trans
    ((a.clearSlot.keep.frame u (by omega)).trans (serviceLow a.service u lo))

#print axioms Object.issued
#print axioms Object.after

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
