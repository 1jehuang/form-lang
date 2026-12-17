import FormLang.Architecture.ServiceResidentEchoOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Outcome.unique {v st d i r out j l pass n t j' l' pass' n' t'}
    (a : Outcome v st d i r out j l pass n t)
    (b : Outcome v st d i r out j' l' pass' n' t') :
    n = n' ∧ t = t' ∧ j = j' ∧ l = l' ∧ pass = pass' := by
  have hn := (b.first n).2.1.mp ((a.first n).2.1.mpr rfl)
  subst n'
  have ht := Option.some.inj (a.path.run.symm.trans b.path.run)
  subst t'
  refine ⟨rfl, rfl, a.reads.symm.trans b.reads, a.rx.symm.trans b.rx, ?_⟩
  have hf : pass = false ↔ pass' = false := by
    rw [← target_fail (source v out) pass, ← target_fail (source v out) pass', ← a.pc, ← b.pc]
  cases pass <;> cases pass' <;> simp at hf ⊢

#print axioms Outcome.unique

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
