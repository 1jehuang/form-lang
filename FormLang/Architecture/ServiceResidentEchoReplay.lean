import FormLang.Architecture.ServiceResidentEchoOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Any paid prefix, including a refusal, replays from just the consumed tape intervals. -/
theorem Outcome.cut {v st d i r out j l pass n t k b}
    (a : Outcome v st d i r out j l pass n t)
    (p : run st d k (initial v i r out) = some b) :
    i ≤ b.reads ∧ b.reads ≤ j ∧ r ≤ b.rx ∧ b.rx ≤ l ∧
    b.reads + b.rx ≤ i + r + k ∧ b.sent = out ∧ Trail st d (n-k) b t ∧
    ∀ st' d', (∀ q, i ≤ q → q < b.reads → st' q = st q) →
      (∀ q, r ≤ q → q < b.rx → d' q = d q) → Trail st' d' k (initial v i r out) b := by
  obtain ⟨pre, post⟩ := (a.first k).2.2 b p
  obtain ⟨hi, hr, budget, replay⟩ := pre.causal
  obtain ⟨hj, hl, _⟩ := post.causal
  exact ⟨hi, a.reads ▸ hj, hr, a.rx ▸ hl, budget, pre.frame.1, post, replay⟩

#print axioms Outcome.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
