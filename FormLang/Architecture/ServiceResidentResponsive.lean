import FormLang.Architecture.ServiceResidentResponsiveConstruct
import FormLang.Architecture.ServiceResidentResponsiveLedger
import FormLang.Architecture.ServiceResidentResponsiveMissing
import FormLang.Architecture.ServiceResidentResponsiveNoDeadline
import FormLang.Architecture.ServiceResidentResponsiveStart
import FormLang.Architecture.ServiceResidentResponsiveTail

namespace FormLang.Architecture.ServiceResidentWitnessElf.Responsive
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Sys.KResident (Header Batch Entry)
open Circulate (Row End invoice)
open Roundtrip (Port Turn Session Safe Final Leg Result)
open ServiceResidentBus (Pulse ticks)
open Bootstrap (Source log Endpoint Released)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

/-- The work ceiling applies to *every* such completion, not just to a
particular witness of progress. Qualitative progress does not require this
extra premise. A live service has the sharper actual-turn bound in billed. -/
theorem Frontier.deadline {u v k t} (a : Frontier ram x ie st d irq n v)
    (time : ticks q = n) (e : Finish ram x ie st d irq q f u k t)
    (w : Window st cap) : k ≤ limit cap := by
  cases e with
  | prior => rw [time]; exact Nat.le_trans (a.budget cap w) (earlier cap)
  | service r =>
    obtain ⟨actual,top⟩ := billed w r (by intro _ _ _ e; cases e)
    exact Nat.le_trans actual top

/-- The CPU frontier is fixed before choosing the exterior schedule or
service inputs. It ends either in OUT or the first CALL. In the latter case
we continue the actual service. Work thereafter uses reference guest units,
not a physical clock or a bound on exterior traffic. -/
def Progress (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) : Prop :=
  ∃ n v, Frontier ram x ie st d irq n v ∧
    ∀ q, ticks q = n → ∃ u rs, Relay.execute x ie st d irq q = some (u,rs) ∧
      Relay.Terminal u ∧ Endpoint ram x ie st d irq q u ∧
      ∀ f, ∃ k t, Finish ram x ie st d irq q f u k t ∧ n ≤ k ∧ Clean x t ∧
        ∀ cap, Window st cap → k ≤ limit cap

theorem progress (boot : Startup.Run ram cpu plan x) (a : ResponsiveInput st irq)
    (ie : Bool) (d : Status) : Progress ram x ie st d irq := by
  obtain ⟨n,v,front⟩ := first boot a ie d
  refine ⟨n,v,front,?_⟩
  intro q time
  obtain ⟨u,rs,path,term,point,more⟩ := front.atTicks boot a q time
  refine ⟨u,rs,path,term,point,?_⟩
  intro f
  obtain ⟨k,t,finish,le,clean⟩ := more f
  exact ⟨k,t,finish,le,clean,fun _ => front.deadline time finish⟩

/-- Unconditional classification is retained. Only the progress corollary
requires response. No kernel, transport or hardware success is postulated. -/
theorem execute (ram : BootByteWalk.Bytes) (cpu : XSt) (plan : ServicePilotProbeBoot.Plan) :
    ∃ x, Startup.Run ram cpu plan x ∧ Bootstrap.Contract ram x ∧
      ∀ ie st d irq, ResponsiveInput st irq → Progress ram x ie st d irq := by
  obtain ⟨x,boot,base⟩ := Bootstrap.execute ram cpu plan
  exact ⟨x,boot,base,fun ie _ d _ a => progress boot a ie d⟩

#print axioms Frontier.deadline
#print axioms Progress
#print axioms progress
#print axioms execute

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
