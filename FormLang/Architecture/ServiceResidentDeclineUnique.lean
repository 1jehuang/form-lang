import FormLang.Architecture.ServiceResidentDeclineDispatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus

private theorem declineStop {ram x ie st d f q k s u r l}
    (w : Window st d k s u) (seg : Segment ram x ie st d f q k s u)
    (ok : decline x ie st d f q r l ≠ none) : ticks r = k ∧ u.pc = 0x11e450 := by
  unfold decline at ok
  rw [seg.project] at ok
  cases path : run st d (ticks r) s with
  | none => rw [path] at ok; exact (ok rfl).elim
  | some t =>
    rw [path] at ok
    have pc : t.pc = 0x11e450 := by
      apply Decidable.byContradiction
      intro bad
      apply ok
      change (if t.pc = 0x11e450 then _ else none) = none
      exact ite_eq_right bad
    have eq := (w.first _).mp ⟨t, path, Or.inl pc⟩
    rw [eq, w.path.run] at path
    exact ⟨eq, (congrArg S.pc (Option.some.inj path)).trans pc⟩

theorem only {ram x h ie st d f q s k u v} (a : Rejected ram x h st d s k u v)
    (seg : Segment ram x ie st d f q k s u) (r l : List Pulse)
    (ok : decline x ie st d f q r l ≠ none) : ticks r = k :=
  (declineStop a.path seg ok).1

theorem skipped {ram x h ie st d f q s b j y v} (a : Loaded ram x h b st d s j y v)
    (seg : Segment ram x ie st d f q (price b s.reads j) s v) (r l : List Pulse) :
    decline x ie st d f q r l = none := by
  classical
  apply Decidable.byContradiction
  intro ok
  exact (by decide : (0x11e450 : Nat) ≠ 0x11ec40)
    ((declineStop a.path seg ok).2.symm.trans a.entry.2.1)

#print axioms only
#print axioms skipped

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
