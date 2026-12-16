import FormLang.Architecture.ServiceResidentDeclineObserve
import FormLang.Architecture.ServiceResidentSubmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

open ServiceResidentBus ServiceResidentWipe

/-- Recover the CPU cut and the exact RAM overlay and replies of its bus schedule. -/
theorem origin {ram cpu plan x ie st d f q s rs} (boot : Startup.Run ram cpu plan x)
    (run : Done.Bus.execute x ie st d f q = some (.active s, rs)) (pc : s.pc = 0x11e4c0) :
    ∃ u, Done.launch x ie st d f (ticks q) = some (.active u) ∧ u.pc = 0x11e4c0 ∧
      s = Enroll.Fabric.overlay (Nonce.Shared.traffic x q).1 u ∧ rs = (Nonce.Shared.traffic x q).2 := by
  rw [Done.Bus.factor boot] at run
  cases h : Done.launch x ie st d f (ticks q) with
  | none => rw [h] at run; contradiction
  | some v =>
    rw [h] at run
    cases v <;> simp only [Option.map_some, Done.Bus.merge, Done.Bus.install, Option.some.injEq,
      Prod.mk.injEq, Done.State.active.injEq, reduceCtorEq, false_and] at run
    case active u =>
      obtain ⟨rfl, rfl⟩ := run
      exact ⟨u, rfl, pc, rfl, rfl⟩

/-- Successful intake requires an active search handoff. -/
theorem launched {x ie st d f q r u rs} (run : execute x ie st d f q r = some (u, rs)) :
    ∃ s replies, Done.Bus.execute x ie st d f q = some (.active s, replies) ∧ s.pc = 0x11e4c0 := by
  unfold execute at run
  cases h : Done.Bus.execute x ie st d f q with
  | none => rw [h] at run; contradiction
  | some z =>
    rw [h] at run
    obtain ⟨v, replies⟩ := z
    cases v <;> try contradiction
    case active s =>
      refine ⟨s, replies, rfl, ?_⟩
      by_cases bad : s.pc = 0x11e4c0
      · exact bad
      simp [bad] at run

#print axioms origin
#print axioms launched

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
