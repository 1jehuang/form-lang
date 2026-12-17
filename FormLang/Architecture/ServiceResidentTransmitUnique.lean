import FormLang.Architecture.ServiceResidentTransmitOutcome
import FormLang.Architecture.ServiceResidentAbortCausal

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem Outcome.unique {v st i out j ok ops t j' ok' ops' t'}
    (a : Outcome v st i out j ok ops t) (b : Outcome v st i out j' ok' ops' t') :
    j = j' ∧ ok = ok' ∧ ops = ops' ∧ t = t' := by
  obtain ⟨rfl, rfl, rfl⟩ := a.walk.unique b.walk
  exact ⟨rfl, rfl, rfl, Option.some.inj (a.path.run.symm.trans b.path.run)⟩

theorem Outcome.replay {v st i out j ok ops t} (a : Outcome v st i out j ok ops t)
    (st' : Status) (same : ∀ n, i ≤ n → n < j → st' n = st n) :
    Outcome v st' i out j ok ops t := by
  refine ⟨ServiceResident.Abort.causal a.walk same, ?_, a.pc, a.reads, a.wire⟩
  have cost : bill st' i j ok ops.length = bill st i j ok ops.length := by
    cases ok with
    | true => rfl
    | false =>
      have lo : i + ops.length + 1 ≤ j := (sent a.walk).2.2.1
      unfold bill pulse
      rw [same (j-1) (by omega) (by omega)]
  rw [cost]
  apply a.path.causal.2.2 st'
  rw [a.reads]
  exact same

#print axioms Outcome.unique
#print axioms Outcome.replay

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
