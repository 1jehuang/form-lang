import FormLang.Architecture.ServiceResidentResponsiveInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source Run log Endpoint Released)
open ServiceResidentWipe
/-- End-to-end projected work from the armed kernel. Either the raw front
already released the machine or its first CALL was continued on the same
tapes. The final state is the actual wipe, not a nominal return status. -/
inductive Finish (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (q : List Pulse) (f : Controller.Inputs) :
    Done.State → Nat → Done.State → Prop where
  | prior {u} (p : Released x q u) : Finish ram x ie st d irq q f u (ticks q) u
  | service {v h b s j y rows out xs ok t z}
      (r : Bootstrap.Run ram x ie st d irq q v h b s j y f rows out xs (.exit ok t z)) :
      Finish ram x ie st d irq q f (.active v) (Bootstrap.cost q rows out xs) (.scrub t z)

/-- One externally visible postcondition for every early and later OUT. -/
structure Clean (x : XSt) (t : Done.State) : Prop where
  control : ∃ z ok, Bootstrap.cleaner x t = some z ∧ Bootstrap.CleanCPU ok z ∧
    Done.Bus.output x t = some (0xf4,Scrub.codeFor ok)
  memory : Cleared (Done.Bus.memory t)

variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

theorem Finish.clean {u t} (p : Finish ram x ie st d irq q f u n t) : Clean x t := by
  cases p with
  | prior e => exact ⟨e.control,e.cleared⟩
  | @service _ _ _ _ _ _ _ _ _ ok t z r =>
    have e : Roundtrip.Erased ok t z := r.safe
    exact ⟨⟨z,ok,rfl,⟨e.1,e.2.2⟩,e.1⟩,e.2.1⟩

theorem Finish.charged {u t} (p : Finish ram x ie st d irq q f u n t) : ticks q ≤ n := by
  cases p with
  | prior => exact Nat.le_refl _
  | service => unfold Bootstrap.cost; omega

#print axioms Finish
#print axioms Clean
#print axioms Finish.clean
#print axioms Finish.charged

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
