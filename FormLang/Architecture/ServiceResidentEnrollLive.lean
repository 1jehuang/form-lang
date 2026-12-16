import FormLang.Architecture.ServiceResidentEnrollFrame
import FormLang.Architecture.ServiceResidentState

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

/-- The account bank and nonce come directly from the executed state.
Reuse the boot projection only for words outside those writes and spills. -/
theorem live {ram x p h} {y : XSt} (set : Prime.Setup x p) (boot : Startup.Armed ram x)
    (valid : Header.Valid h) (sp : y.r RSP = 0x11af90)
    (banked : Admission.Holds (bank h.accounts) y) (nonce : y.m.mem 0x11b408 = h.nonce)
    (away : ∀ a, (a < 0x11af90 ∨ 0x11b900 ≤ a ∨ a = 0x11b400) → y.m.mem a = p.mem a) :
    Controller.Live ram h.nonce 0 (bank h.accounts) [] y ∧
    Scheduler.Table y (Sys.Kernel.rec 15) 0 ∧ ServicePilotRecurring.counter y = 0 := by
  obtain ⟨l, table, zero⟩ := Controller.boot valid boot
  have keep (a : Nat) (ha : a < 0x11af90 ∨ 0x11b900 ≤ a ∨ a = 0x11b400) :
      y.m.mem a = (Controller.start x h).m.mem a := by
    rw [away a ha, set.live valid, Prime.resumed]
    symm
    refine (Prologue.spills_frame ?_ a (by omega)).trans ?_
    · rfl
    exact BootBank.project_frame valid _ a (by omega) (by omega)
  refine ⟨⟨sp, l.ready.transport (sp.trans l.sp.symm) ?_, banked,
    l.pending.transport ?_, (keep _ (by decide)).trans l.seq, nonce,
    l.fresh.transport ?_⟩, table.transport ?_, (keep 0x117018 (by decide)).trans zero⟩
  · exact fun a hi => keep a (by omega)
  · exact fun a lo _ => keep a (by omega)
  · exact fun a lo => keep a (by omega)
  · exact fun a gp => keep a (by unfold Scheduler.GP at gp; omega)

#print axioms live
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
