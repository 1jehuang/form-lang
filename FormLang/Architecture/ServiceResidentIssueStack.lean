import FormLang.Architecture.ServiceResidentIssueSettle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)

private theorem Service.savedCell {ram w device d r b j} (path : Service ram w device d r b j)
    (sp : w.r RSP = 0x11af90) (u : Nat) (lo : 0x11afe8 ≤ u) (top : u ≤ 0x11b018) :
    b.m.mem u = w.m.mem u := by
  cases path with
  | reject | cancel => rfl
  | invoke hand guest result =>
    have p := guest.fills
    have rsp := result.post.sp.symm.trans result.sp
    rw [ServicePilotRestoreRaw.off _ _ (by unfold ServicePilotKeptMasked.Masked; omega),
      result.post.frame _ (by unfold ServiceResidentReset.Written; omega), p.stack _ (by omega),
      guest.result.above _ (by rw [hand.sp]; omega)]
    exact hand.saved _ (by omega) (by omega)

/-- The caller's saved words survive actual issue, service, publication and advance. -/
theorem Settled.saved {ram f nonce n s t fs x e y w b j origin}
    (a : Settled ram f nonce n s t fs x e y w b j) (saved : Prologue.Saved origin x) :
    Prologue.Saved origin (Controller.complete b e.frame.owner) := by
  obtain ⟨_, _, d⟩ := a.projected
  have sp := a.issue.regs.1.trans d.before.sp
  apply saved.transport
  intro u lo hi
  exact (a.output.frame u (by omega)).trans ((a.clearSlot.keep.frame u (by omega)).trans
    ((a.service.savedCell sp u lo hi).trans ((a.issue.mirror u (by omega) (by omega)).trans
      (Admission.frame x a.issue.parsed.row.owner u (.inl (by omega))))))

#print axioms Settled.saved
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
