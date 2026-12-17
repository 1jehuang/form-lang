import FormLang.Architecture.ServiceResidentResume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

private theorem untouched {s f r t i} (step : Sys.KServiceSession.Step s f r t)
    (ne : i ≠ f.owner) : t i = s i := by
  cases step with
  | malformed => rfl
  | decoded ok _ => simp [Sys.KTrace.update, (Frame.bounds ok).1, ne]

/-- Acknowledgement preserves word bounds and changes no other resident account. -/
theorem accounts {ram f nonce count x e a} (p : Work ram f nonce count x e a)
    {origin u w i r out k z}
    (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z)) (words : Issue.Words x) :
    Issue.Words (Echo.machine z) ∧
    (∀ j, j < 16 → Admission.account Admission.bankLayout (Echo.machine z) j = a.after j) ∧
    (∀ j, j < 16 → j ≠ e.frame.owner → Admission.account Admission.bankLayout (Echo.machine z) j =
      Admission.account Admission.bankLayout x j) := by
  have final := (p.ready ack).held
  refine ⟨?_, final, ?_⟩
  · have held : Admission.Holds a.after (Controller.complete a.result e.frame.owner) := by
      apply p.settled.output.bank.transport
      intro u lo hi
      exact (Scheduler.advance_frame _).keep u (by unfold Scheduler.GP; omega)
        (by unfold Scheduler.Private; omega)
    intro j hj
    rw [final j hj, ← held j hj]
    exact (p.settled.retained words).2 j hj
  · obtain ⟨_, _, d⟩ := p.settled.projected
    intro j hj ne
    exact (final j hj).trans ((untouched d.post.ledger ne).trans (d.before.held j hj).symm)

#print axioms accounts

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
