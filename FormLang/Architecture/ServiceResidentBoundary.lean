import FormLang.Architecture.ServiceResidentPrice
import FormLang.Architecture.ServiceResidentSanitized
import FormLang.Architecture.ServiceResidentSweepCut

/-! Carry the stage invariant through the exact selected prefix. No stage
bytes are sampled or replaced when a frame is cancelled or rejected. The
empty boundary concerns arena, intake and staging, not arbitrary stack,
register, controller or device data. -/
namespace FormLang.Architecture.ServiceResident
open Backend.X64 Sys.KResident ServiceResidentWitnessElf
open Controller (Inputs Through Sweep TurnRun CleanStage Sanitized start)
open ServicePilotRecurring (counter)
open Sys.KReady.Progress (Round)

variable {ram : BootByteWalk.Bytes} {f : Inputs} {x y : XSt} {nonce k : Nat}
  {h : Header} {bs : List Batch} {es : List Entry} {rs : List Round} {u : State}
  {input output : Bytes}

theorem through {rest cs} (run : Through ram f nonce rest x cs es y k) (st : CleanStage x) :
    CleanStage y ∧ k = (es.map billed).sum := by
  induction run with
  | nil => exact ⟨st,rfl⟩
  | cons _ pick _ d _ ih =>
    have sanitized := d.sanitized (st.transport pick.frame)
    obtain ⟨last,price⟩ := ih (sanitized.stage.transport (Scheduler.advance_frame _))
    exact ⟨last, by rw [List.map_cons,List.sum_cons,← price]; exact congrArg (· + _) (delivery_price d).1⟩

theorem clean_sweep {last cs ops a} (run : Sweep ram f nonce last x cs es y ops a k)
    (st : CleanStage x) : CleanStage y := by
  induction run with
  | stop _ miss => exact st.transport miss.call.frame
  | step _ pick _ d _ ih =>
    have sanitized := d.sanitized (st.transport pick.frame)
    exact ih (sanitized.stage.transport (Scheduler.advance_frame _))

theorem clean_turn {s b r} (step : TurnRun ram f h s x b r y k) (st : CleanStage x) :
    CleanStage y :=
  clean_sweep step.path.steps (st.intake step.valid step.cursor step.before)

/-- No stop request or subsequent terminal wipe is used to establish these
properties after NEXT, including after any number of all-skip batches. -/
structure Vacant (ram : BootByteWalk.Bytes) (y : XSt) : Prop where
  fresh : Preemption.Fresh ram y
  stage : CleanStage y
  rows : ∀ i, i < 16 → Intake.Empty y i

theorem Online.vacant (p : Online ram x f h input output bs rs es u y k) : Vacant ram y := by
  have live := p.state.2.2.1
  refine ⟨live.fresh,?_,fun i hi => live.pending.empty i hi (by simp)⟩
  clear live
  induction p with
  | start armed valid => exact Controller.clean_start valid armed
  | next _ t ih => exact clean_turn t ih

theorem Execution.vacant (a : Execution ram x f input output h bs es u rs y k) : Vacant ram y := by
  have live := a.run.live
  refine ⟨live.fresh,?_,fun i hi => live.pending.empty i hi (by simp)⟩
  have valid : Header.Valid h := by cases a.wire with | run v _ => exact v
  have st := Controller.clean_start valid a.armed
  have carry {s v b r e z o m n} (t : Controller.Loop ram f h s v b r e z o m n)
      (clean : CleanStage v) : CleanStage z := by
    induction t with
    | stop => exact clean
    | turn step _ ih => exact ih (clean_turn step clean)
  exact carry a.run.steps st

#print axioms through
#print axioms Online.vacant
#print axioms Execution.vacant
end FormLang.Architecture.ServiceResident
