import FormLang.Architecture.ServiceResidentNotifyDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)

theorem Marker.keep {m m' : Prime.Mem} (obj : Marker m)
    (same : m' 0x1007d0 = m 0x1007d0) : Marker m' := by
  refine Eq.trans ?_ obj
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  have aligned : 0x1007d3 + i.val - (0x1007d3 + i.val) % 8 = 0x1007d0 := by omega
  rw [aligned, same]

theorem Marker.scheduled {x y} (obj : Marker x.m.mem) (frame : Scheduler.Frame x y) :
    Marker y.m.mem := obj.keep (ServiceResidentWipe.Scrub.scheduled frame _ (.inl (by decide)))

private theorem serviceLow {ram w d decision response b j}
    (p : Issue.Service ram w d decision response b j) (u : Nat) (lo : u < 0x101000) :
    b.m.mem u = w.m.mem u := by
  cases p with
  | reject | cancel => rfl
  | invoke hand inv done =>
    have stack := done.post.stack.lo
    refine Eq.trans (ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega)) ?_
    exact (done.post.frame u (by unfold ServiceResidentReset.Written; omega)).trans
      ((Reclaim.guest_low u lo inv).trans (hand.below u (by omega)))

theorem Marker.published {ram f nonce n s t fs x e y w b j} (obj : Marker x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    Marker (Controller.publish b e.frame.owner).m.mem := by
  apply obj.keep
  exact (a.output.frame 0x1007d0 (by omega)).trans
    ((a.clearSlot.keep.frame 0x1007d0 (by omega)).trans
      ((serviceLow a.service 0x1007d0 (by omega)).trans
        ((a.issue.mirror 0x1007d0 (by omega) (by omega)).trans
          (Admission.frame x a.issue.parsed.row.owner 0x1007d0 (by omega)))))

theorem Marker.after {ram f nonce n s t fs x e y w b j} (obj : Marker x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    Marker (Controller.complete b e.frame.owner).m.mem :=
  (obj.published a).scheduled (Scheduler.advance_frame _)

#print axioms Marker.keep
#print axioms Marker.scheduled
#print axioms Marker.published
#print axioms Marker.after

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
