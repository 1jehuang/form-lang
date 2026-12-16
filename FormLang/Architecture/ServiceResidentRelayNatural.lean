import FormLang.Architecture.ServiceResidentRelayStage
import FormLang.Architecture.ServiceResidentRelayBridge
import FormLang.Architecture.ServiceResidentRelayPacket

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

private theorem mask_law {s : S} (a : Mask.Access s) (x : XSt) (ie : Bool)
    (st d : Status) (f : Mask.Supply) (m : BootByteWalk.Bytes) :
    step x ie st d f (install m (.active s)) =
      (step x ie st d f (.active s)).map (install m) := by
  have off : ¬packet s.pc := by
    have hi := a.hi
    unfold packet Submit.site
    omega
  have h := Done.Bus.action (s := s) (.inr (.inl a)) st d f m
    (fun park => Done.Bus.wake_install park m f)
  simp only [install, step, show (overlay m s).pc = s.pc from rfl, ite_eq_right off,
    Done.stepAt, h]
  cases Done.tick st d f s <;> simp only [Option.map_none, Option.map_some, Done.Bus.hand_install]

/-- Installing arbitrary RAM commutes with a marked instruction, including
an unavailable wake or a stop at the scheduler probe. -/
theorem At.law {ram c plan x ie st d f v} (a : At x ie st d f v)
    (boot : Startup.Run ram c plan x) (m : BootByteWalk.Bytes) :
    step x ie st d f (install m v) = (step x ie st d f v).map (install m) := by
  cases a with
  | front r other =>
    rw [initial_step boot r other]
    have reached := Done.Bus.reached boot r
    have h := Done.Bus.compatible boot ie st d f reached m
    cases reached with
    | before | scrub => exact h
    | @active _ _ _ _ t a p live _ =>
      have off : ¬packet t.pc := by
        unfold packet Submit.site
        rcases Done.Bus.covered a p with exit | mask | tx | park
        · exact False.elim (exit.elim live (other t rfl))
        · have hi := mask.hi
          omega
        · have code := tx.code
          unfold Done.Site at code
          omega
        · rw [park.pc]; decide
      rw [install, step, ite_eq_right (show ¬packet (overlay m t).pc from off)]
      exact h
  | @row n s t path target _ =>
    cases n with
    | zero =>
      rw [show s = t from path]
      cases target with
      | probe pc =>
        rw [install, end_step (s := overlay m t) pc, end_step pc]
        rfl
      | failure _ trail _ => exact mask_law trail.1 x ie st d f m
    | succ n =>
      have access := path.1
      have on : packet (overlay m s).pc := Or.inl access.location
      rw [packet_step access, install, step, ite_eq_left on, Submit.step_overlay access]
      cases Submit.step st d s <;> rfl
  | back trail _ _ _ => exact mask_law trail.1 x ie st d f m
  | wipe reached => exact Done.Bus.compatible boot ie st d f reached m

#print axioms At.law

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
