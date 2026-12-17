import FormLang.Architecture.ServiceResidentRenewDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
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

theorem published_low {ram f nonce n s t fs x e y w b j}
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) (p : Nat) (lo : p < 0x101000) :
    (Controller.publish b e.frame.owner).m.mem p = x.m.mem p := by
  exact (a.output.frame p (by omega)).trans
    ((a.clearSlot.keep.frame p (by omega)).trans
      ((serviceLow a.service p lo).trans
        ((a.issue.mirror p (by omega) (by omega)).trans
          (Admission.frame x a.issue.parsed.row.owner p (by omega)))))

theorem Literal.keep {m m' : Prime.Mem} (obj : Literal m)
    (same : ∀ p, p < 0x101000 → m' p = m p) : Literal m' := by
  refine Eq.trans ?_ obj
  unfold ServiceLoader.block
  apply congrArg List.ofFn
  funext i
  unfold Prime.image
  rw [same _ (by omega)]

theorem Literal.scheduled {x y} (obj : Literal x.m.mem) (frame : Scheduler.Frame x y) :
    Literal y.m.mem := obj.keep fun p lo => ServiceResidentWipe.Scrub.scheduled frame p (.inl lo)

theorem Literal.published {ram f nonce n s t fs x e y w b j} (obj : Literal x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    Literal (Controller.publish b e.frame.owner).m.mem :=
  obj.keep (published_low a)

theorem Literal.after {ram f nonce n s t fs x e y w b j} (obj : Literal x.m.mem)
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    Literal (Controller.complete b e.frame.owner).m.mem :=
  (obj.published a).scheduled (Scheduler.advance_frame _)

#print axioms published_low
#print axioms Literal.keep
#print axioms Literal.scheduled
#print axioms Literal.published
#print axioms Literal.after

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
