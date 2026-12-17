import FormLang.Architecture.ServiceResidentAdvanceRoute
import FormLang.Architecture.ServiceResidentAdvanceSites

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)

theorem probe {x : XSt} (code : Code x.m.mem) (sp : x.r RSP = 0x11af90) :
    Span 3 (.caller ⟨0x11e541,x⟩) (.native 0 (Scheduler.enter .probe x)) := by
  let a := x.set 6 64
  let b := a.set 7 16
  have first : Span 1 (.caller ⟨0x11e541,x⟩) (.caller ⟨0x11e546,a⟩) := by
    refine Span.one sp ?_ (fun _ _ _ => rfl)
    simp only [step, ite_eq_right (by decide : ¬ exit 0x11e541), at_11e541 code]
    rfl
  have second : Span 1 (.caller ⟨0x11e546,a⟩) (.caller ⟨0x11e54b,b⟩) := by
    refine Span.one sp ?_ (fun _ _ _ => rfl)
    have c : Code a.m.mem := code
    simp only [step, ite_eq_right (by decide : ¬ exit 0x11e546), at_11e546 c]
    rfl
  have last : Span 1 (.caller ⟨0x11e54b,b⟩) (.native 0 (Scheduler.enter .probe x)) := by
    refine Span.one sp ?_ (fun p h _ => (Scheduler.entered .probe sp).keep p h)
    have c : Code b.m.mem := code
    simp only [step, ite_eq_right (by decide : ¬ exit 0x11e54b), at_11e54b c, Option.bind_eq_bind, Option.bind]
    dsimp only [act]
    apply Eq.trans (ite_eq_left (show 0x11e54b+5+0x6f0 = 0x11ec40 ∧ linked b.m.mem = true from ⟨rfl,(selector c).1⟩))
    rfl
  exact (first.join second).join last

#print axioms probe
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
