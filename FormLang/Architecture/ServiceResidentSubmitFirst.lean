import FormLang.Architecture.ServiceResidentSubmitSweep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)

/-- First pick in the fixed 64-bit resident projection, not a claim of
hardware or C reachability. -/
theorem Completion.first {ram f h y b bs es u z k}
    (a : Completion ram f h y b bs es u z k) (ok : Batch.Valid h h.start b)
    (active : Scheduler.Active y (Sys.Kernel.rec h.start.cursor) b.mask) :
    ∃ e tail c w, (play h.start b).entries = e::tail ∧ Scheduler.Pick y w b.mask c ∧
      c.owner = e.frame.owner := by
  have ne : (play h.start b).entries ≠ [] := by
    intro empty
    have frames := play_frames h.start b
    rw [empty] at frames
    apply Sys.KReady.Progress.BatchMask.nonempty ⟨ok.nonempty,ok.maskFits⟩
      (show h.start.cursor < 16 by change 15 < 16; decide)
    simpa [Batch.frames,Batch.order] using frames.symm
  obtain ⟨r,_,_,_,_,_,_,_,_,sw,_⟩ := a.path
  have steps := sw.steps
  generalize Controller.receipts _ _ _ = ops, Scheduler.cost _ = cost at steps
  generalize r.hits = cs at steps
  generalize eq : (play h.start b).entries = entries at steps
  cases steps with
  | stop => exact (ne eq).elim
  | @step _ w _ _ m c _ e tail _ _ _ _ _ _ _ _ pick owner delivery _ =>
    obtain ⟨v,ret,_⟩ := pick.call
    have mask := ret.mask
    obtain ⟨_,_,run,_,rfl⟩ := ret.path
    have sp := pick.frame.sp.symm.trans delivery.before.sp
    have live := (Scheduler.entered .probe sp).live.trans active.mask
    have same : m = b.mask := mask.symm.trans ((run.preserved 13 (by decide)).trans live)
    exact ⟨e,tail,c,w,rfl,same ▸ pick,owner⟩

#print axioms Completion.first
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
