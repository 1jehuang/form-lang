import FormLang.Architecture.ServiceResidentDoneClock
import FormLang.Architecture.ServiceResidentDoneEffect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Every controller cut replays under changes beyond its observed input prefixes. -/
theorem Clock.prefix_run {st d f s n t} (c : Clock st d f s n t) (k : Nat) (le : k ≤ n) :
    ∃ v, drive st d f k s = some v ∧ Flow st d f k s v ∧ Mask.Keeps s.base v.base ∧
      v.reads ≤ t.reads ∧ v.rx ≤ t.rx ∧ (∃ ys, t.sent = v.sent ++ ys) ∧
      ∀ (alt data : Status) (g : Mask.Supply),
        (∀ q, q < v.reads → alt q = st q) → (∀ q, q < v.rx → data q = d q) →
        (∀ q, q < v.reads → g q = f q) → drive alt data g k s = some v := by
  obtain ⟨v, run, pre, post⟩ := c.cuts k le
  obtain ⟨keep, _, _, _, replay⟩ := pre.effect
  obtain ⟨_, reads, rx, sent, _⟩ := post.effect
  refine ⟨v, run, pre, keep, reads, rx, sent, ?_⟩
  intro alt data g A B G
  exact (replay alt data g (fun q _ => A q) (fun q _ => B q) (fun q _ => G q)).run

#print axioms Clock.prefix_run

end FormLang.Architecture.ServiceResidentWitnessElf.Done
