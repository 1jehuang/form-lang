import FormLang.Architecture.ServiceResidentResumeDelivery

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)

/-- Observations of an acknowledged exchange in the fixed resident projection. -/
theorem Work.observed {ram f nonce count x e a} (h : Work ram f nonce count x e a) {origin u w i r out k z}
    (ex : Refusal.Exchange origin a.pub u w i r out k (.ack z)) :
    (∀ p, p < 0x101000 → (Echo.machine z).m.mem p = a.pub.m.mem p) ∧
    (Echo.machine z).m.mem 0x109000 = a.pub.m.mem 0x109000 ∧
    z.sent = out ++ e.bytes nonce ∧ z.rx = r+17 ∧ z.bp = e.frame.owner ∧
    i+52 ≤ z.reads ∧ z.reads ≤ i+52000000 := by
  cases ex with
  | accepted tx rx =>
    have mem (p) (hp : ¬ Echo.Scratch p) : (Echo.machine z).m.mem p = a.pub.m.mem p :=
      (rx.path.frame.2.2.1 p hp).trans (congrFun tx.path.frame.2.2.1 p)
    refine ⟨fun p hp => mem p (by unfold Echo.Scratch; omega),
      mem _ (by unfold Echo.Scratch; decide), rx.path.frame.1.trans ?_,
      rx.rx.trans rx.plan.time.1, rx.owner.trans (h.source.preserves tx.path).2.2.2.2.1, ?_⟩
    · rw [← h.source.record]
      exact tx.result.2.2.1.mpr rfl
    · obtain ⟨_, full, _, tl, th, _⟩ := tx.result
      have len := full.mp rfl
      simp only [↓reduceIte] at tl th
      have te := tx.reads
      have re := rx.reads
      have bounds := rx.plan.time
      omega

#print axioms Work.observed
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
