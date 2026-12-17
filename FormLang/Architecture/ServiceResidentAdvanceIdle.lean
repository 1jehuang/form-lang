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
open Dispatch.Low (touch)

theorem idle {x : XSt} (code : Code x.m.mem) (sp : x.r RSP = 0x11af90) :
    Span 4 (.caller ⟨0x11eb05,x⟩) (.native 0 (Scheduler.enter .idle (touch x 0x11af98))) := by
  let y := x.set 6 64
  let z := y.set 7 16
  let t := touch x 0x11af98
  let w := ((Scheduler.spill .idle t).set 6 64).set 7 16
  have saved : save z = w := by
    have h : slot z = 0x11af98 := by change (x.r RSP + 8) % 2^64 = _; rw [sp]
    unfold save
    rw [h]
    rfl
  have mem : ∀ a, a ≠ 0x11af98 → w.m.mem a = x.m.mem a := fun _ ne => ite_eq_right ne
  have post : Code w.m.mem := code.keep fun a lo _ => mem a (by omega)
  have a : Span 1 (.caller ⟨0x11eb05,x⟩) (.caller ⟨0x11eb0a,y⟩) := by
    refine Span.one sp ?_ (fun _ _ _ => rfl)
    simp only [step, ite_eq_right (show ¬exit 0x11eb05 by decide), at_11eb05 code]; rfl
  have b : Span 1 (.caller ⟨0x11eb0a,y⟩) (.caller ⟨0x11eb0f,z⟩) := by
    refine Span.one sp ?_ (fun _ _ _ => rfl)
    have c : Code y.m.mem := code
    simp only [step, ite_eq_right (show ¬exit 0x11eb0a by decide), at_11eb0a c]; rfl
  have c : Span 1 (.caller ⟨0x11eb0f,z⟩) (.caller ⟨0x11eb14,w⟩) := by
    refine Span.one sp ?_ (fun p off _ => mem p (fun e => off (.inr e)))
    have h : Code z.m.mem := code
    simp only [step, ite_eq_right (show ¬exit 0x11eb0f by decide), at_11eb0f h]
    rw [← saved]; rfl
  refine ((a.join b).join c).join (Span.one sp ?_ ?_)
  · simp only [step, ite_eq_right (show ¬exit 0x11eb14 by decide), at_11eb14 post, Option.bind_eq_bind, Option.bind, act, true_and, (selector post).1, ite_true]
    rfl
  · intro p off _
    exact ((Scheduler.entered (x := t) .idle sp).keep p off).trans (mem p (fun e => off (.inr e))).symm

#print axioms idle
end FormLang.Architecture.ServiceResidentWitnessElf.Advance
