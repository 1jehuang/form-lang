import FormLang.Architecture.ServiceResidentIssueLaunch
import FormLang.Architecture.ServiceResidentAbortFlag

/-! Refusal flag preservation in the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Refusal
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)

theorem loaded {ram x h b st d s j y v} (l : Submit.Loaded ram x h b st d s j y v) :
    (Enroll.machine y).r 14 = 0 := by
  obtain ⟨c, ax, dx, z, f, _, rfl, _⟩ := l.link
  rfl

theorem picked {w u m c} (p : Scheduler.Pick w u m c) (sp : u.r RSP = 0x11af90) :
    u.r 14 = w.r 14 := by
  have h := (Scheduler.enteredWithFlag .probe (p.frame.sp.symm.trans sp)).2
  obtain ⟨z,r,_,_,rfl⟩ := p.call
  obtain ⟨_,y,native,_,rfl⟩ := r.path
  exact (native.preserved 14 (by decide)).trans h

theorem advanced {ram f nonce n s t fs x e y w b j}
    (a : Issue.Settled ram f nonce n s t fs x e y w b j) :
    (Controller.complete b e.frame.owner).r 14 = x.r 14 := by
  rw [Controller.complete, Scheduler.advance, set_r, ite_eq_right (by decide),
    Controller.publish, Publish.regs, a.clearSlot.keep.regs 14, a.caller.2.2.2]

#print axioms loaded
#print axioms picked
#print axioms advanced
end FormLang.Architecture.ServiceResidentWitnessElf.Refusal
