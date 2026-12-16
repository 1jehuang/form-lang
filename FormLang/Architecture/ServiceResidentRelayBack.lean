import FormLang.Architecture.ServiceResidentRelayStage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- The last mask step hands the resident state to the scrub invariant. -/
theorem tail_stage {x ie st d f n s v} (path : Mask.Trail st d n s v)
    (pc : v.pc = 0x1003da) (fixed : Enroll.Fabric.Fixed x s)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523) :
    At x ie st d f (Done.hand ie s) := by
  cases n with
  | zero =>
    obtain rfl : s = v := path
    rw [Done.hand, ite_eq_left pc]
    apply At.wipe
    apply Done.Bus.Reached.scrub fixed
    rw [pc]
    exact ⟨⟨false,map.toMapped⟩,0,rfl⟩
  | succ n =>
    have a := path.1
    have lo := a.lo
    have hi := a.hi
    have away : s.pc ≠ 0x1003da := by omega
    rw [Done.hand, ite_eq_right away]
    exact .back path pc fixed map

theorem back_next {x ie st d f n s v t} (path : Mask.Trail st d (n+1) s v)
    (pc : v.pc = 0x1003da) (fixed : Enroll.Fabric.Fixed x s)
    (map : ServiceResidentBus.Certified (machine v) 0x1003da false 20523)
    (run : step x ie st d f (.active s) = some t) : At x ie st d f t := by
  obtain ⟨a,u,e,rest⟩ := path
  have lo := a.lo
  have hi := a.hi
  have outside : ¬packet s.pc := by unfold packet Submit.site; omega
  have off : ¬Done.Site s.pc := by unfold Done.Site; omega
  rw [step, ite_eq_right outside, Done.stepAt, Done.tick, ite_eq_right off,
      Mask.advance, ite_eq_right (by omega), e, Option.map_some] at run
  cases run
  have one : Mask.Trail st d 1 s u := ⟨a,u,e,rfl⟩
  exact tail_stage rest pc (Done.Bus.fixed fixed (f := f) (.cpu (.cpu one))) map

#print axioms tail_stage
#print axioms back_next

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
