import FormLang.Architecture.ServiceResidentEnrollExecute
import FormLang.Architecture.ServiceResident

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- Machine obligations for the projected loop. Unlike Installed, these
do not require the first mask PC or the pre-poll volatile registers. -/
structure Prepared (ram : BootByteWalk.Bytes) (x : XSt) (h : Header) (v : S) : Prop where
  ready : Controller.Live ram h.nonce 0 (bank h.accounts) [] (machine v)
  ring : Scheduler.Table (machine v) (Sys.Kernel.rec 15) 0
  zero : ServicePilotRecurring.counter (machine v) = 0
  saved : Prologue.Saved x (machine v)
  safe : ServiceResidentWipe.Scrub.Text (ServicePilotLiveDecode.bytes (machine v)) ∧
    Controller.CleanStage (machine v)

theorem Installed.prepared {ram x h v} (a : Installed ram x h v) : Prepared ram x h v :=
  ⟨a.ready,a.ring,a.zero,a.saved,a.safe⟩

#print axioms Installed.prepared

/-- Drain the session from the prepared machine in the fixed 64-bit resident projection. -/
theorem Prepared.drain {ram x h v input output bs es u} (a : Prepared ram x h v)
    (wire : Session input output h bs es u) (f : Controller.Inputs) :
    ∃ rs y k, Sys.KReady.Progress.Rounds (Sys.Kernel.rec 15) (bs.map Batch.mask) rs
      (Sys.Kernel.rec u.cursor) ∧ Controller.Drained ram f h h.start (machine v) bs rs es u y k := by
  obtain ⟨_,cur,legal⟩ := Sys.KReady.Progress.session_order wire
  obtain ⟨rs,tr,_⟩ := Sys.KReady.Progress.rounds_exist (show 15 < 16 by decide) legal
  rw [← cur] at tr
  cases wire with
  | run _ d =>
    obtain ⟨y,k,run⟩ := Controller.loop d (by change 15 < 16; decide) a.ready a.ring
      (by rw [a.zero]; exact Nat.zero_le _) tr f
    exact ⟨rs,y,k,tr,run⟩

#print axioms Prepared.drain

theorem Installed.drain {ram x h v input output bs es u} (a : Installed ram x h v)
    (wire : Session input output h bs es u) (f : Controller.Inputs) :
    ∃ rs y k, Sys.KReady.Progress.Rounds (Sys.Kernel.rec 15) (bs.map Batch.mask) rs
      (Sys.Kernel.rec u.cursor) ∧ Controller.Drained ram f h h.start (machine v) bs rs es u y k :=
  a.prepared.drain wire f

#print axioms Installed.drain

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll