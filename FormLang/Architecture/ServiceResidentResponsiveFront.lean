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
variable {ram : BootByteWalk.Bytes} {cpu x : XSt} {plan : ServicePilotProbeBoot.Plan}
variable {ie : Bool} {st d : Status} {irq : Mask.Supply} {q : List Pulse}
variable {h : Header} {b : Batch} {s y v : S} {j n : Nat}
variable {f : Controller.Inputs} {rows : List Row} {out : End}
variable {xs : List Leg} {dst : Result}
variable {cap : Nat}

/-- The same first stop for all exterior schedules with these CPU ticks.
A finite stop need not come with a global bound on future status samples. -/
structure Frontier (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (irq : Mask.Supply) (n : Nat) (t : Done.State) : Prop where
  path : Relay.End ram x ie st d irq n t
  clock : Relay.Limit x ie st d irq n t
  budget : ∀ cap, Window st cap → n ≤ initialLimit cap

theorem sameFront {u m t} (p : Relay.Limit x ie st d irq n t)
    (r : Relay.Limit x ie st d irq m u) : n = m ∧ t = u := by
  have count := Relay.count n
  have eq := (r.first _).mp ((p.first _).mpr count)
  rw [count] at eq
  subst m
  exact ⟨rfl,Option.some.inj (p.actual.symm.trans r.actual)⟩

/-- A returned initial mask or DONE reply pays for precisely one cleanup.
The common initial ceiling leaves room for either this path or a packet. -/
theorem returned {t ok} (boot : Startup.Run ram cpu plan x)
    (a : Enroll.Started ram x st d h s) (r : Done.End x st d irq s n t ok)
    (bill : ∀ cap, Window st cap → n ≤ readerLimit cap) :
    Frontier ram x ie st d irq (Enroll.price s.reads h + (n + Scrub.cost ok))
      (.scrub t (Done.last t ok)) := by
  have path : Relay.End ram x ie st d irq _ _ :=
    .prior (ok := ok) (r.finished a ie) r.out
  refine ⟨path,Relay.completed boot path,?_⟩
  intro cap w
  have mask := bill cap w
  have initial := a.maximum
  unfold initialLimit
  unfold readerLimit at mask
  unfold Scrub.cost
  split <;> omega

#print axioms Frontier
#print axioms sameFront
#print axioms returned

end FormLang.Architecture.ServiceResidentWitnessElf.Responsive
