import FormLang.Architecture.ServiceResidentAdvancePlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)

variable {ram f nonce st d j ops x e a v bank fs t n z}

theorem account (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z)
    (words : Issue.Words x) : Issue.Words (Echo.machine z) ∧
    ∀ s, Admission.Holds s (Admission.issue x e.frame.owner) → Admission.Holds s (Echo.machine z) := by
  obtain ⟨_, _, _, _, _, b, _, _, paid, _⟩ := p.sent.origin.path
  have final := p.final.2.1
  constructor
  · have held : Admission.Holds bank (Controller.complete b e.frame.owner) := by
      apply paid.output.bank.transport
      intro u lo hi
      exact (Scheduler.advance_frame _).keep u (by unfold Scheduler.GP; omega)
        (by unfold Scheduler.Private; omega)
    intro i hi
    rw [final i hi, ← held i hi]
    exact (paid.retained words).2 i hi
  · intro s h i hi
    exact (final i hi).trans ((paid.post.paidBefore i hi).symm.trans (h i hi))

#print axioms account

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
