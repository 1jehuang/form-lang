import FormLang.Architecture.ServiceResidentSubmitFrame
import FormLang.Architecture.ServiceResidentSubmitCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Exact stopping and replay at every permitted cut of the fixed 64-bit resident projection. -/
structure Window (st d : Status) (n : Nat) (s t : S) : Prop where
  path : Trail st d n s t
  endAt : stopped t.pc
  first : ∀ k, (∃ u, run st d k s = some u ∧ stopped u.pc) ↔ k = n
  past : ∀ k, n < k → run st d k s = none
  cuts : ∀ k, k ≤ n → ∃ u, run st d k s = some u ∧
    Trail st d k s u ∧ Trail st d (n-k) u t ∧
    (∀ a, Away a → u.base.m.mem a = s.base.m.mem a) ∧
    s.reads ≤ u.reads ∧ u.reads ≤ t.reads ∧ s.rx ≤ u.rx ∧ u.rx ≤ t.rx ∧ u.sent = s.sent ∧
    (∀ alt data : Status, (∀ i, s.reads ≤ i → i < u.reads → alt i = st i) →
      (∀ i, s.rx ≤ i → i < u.rx → data i = d i) → run alt data k s = some u)

theorem window {st d n s t} (p : Trail st d n s t) (e : stopped t.pc) : Window st d n s t := by
  refine ⟨p, e, «exact» p.run e, past p.run e, ?_⟩
  intro k le
  obtain ⟨u, left, right⟩ := p.cut k le
  obtain ⟨reads, rx, sent, replay⟩ := run_effect left.run
  obtain ⟨readsEnd, rxEnd, _⟩ := run_effect right.run
  exact ⟨u, left.run, left, right, left.keep, reads, readsEnd, rx, rxEnd, sent, replay⟩

#print axioms window

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
