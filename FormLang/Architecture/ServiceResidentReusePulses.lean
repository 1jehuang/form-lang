import FormLang.Architecture.ServiceResidentReusePlan

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Keep all I/O and the first `n` CPU pulses, padding any shortfall at the end. -/
def place (q : List Pulse) (n : Nat) : List Pulse :=
  match q, n with
  | [], k => List.replicate k .cpu
  | .io e :: s, k => .io e :: place s k
  | .cpu :: s, 0 => place s 0
  | .cpu :: s, k + 1 => .cpu :: place s k

theorem fit (q : List Pulse) (n : Nat) :
    ticks (place q n) = n ∧ events (place q n) = events q := by
  induction q generalizing n with
  | nil =>
    simp only [place]
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih => exact ⟨congrArg Nat.succ ih.1, ih.2⟩
  | cons p s ih =>
    cases p with
    | io e => exact ⟨(ih n).1, congrArg (List.cons e) (ih n).2⟩
    | cpu =>
      cases n with
      | zero => exact ih 0
      | succ n => exact ⟨congrArg Nat.succ (ih n).1, (ih n).2⟩

theorem unchanged (q : List Pulse) : place q (ticks q) = q := by
  induction q with
  | nil => rfl
  | cons p s ih => cases p <;> exact congrArg (List.cons _) ih

/-- A schedule for the fixed resident projection, not a reachability claim. -/
def schedule (cpu : XSt) (setup : ServicePilotProbeBoot.Plan) (inputs : Controller.Inputs)
    (tail : Nat → UInt8) (enter leave : Bool) (q r : List Pulse) : Plan where
  cpu := cpu
  setup := setup
  inputs := inputs
  tail := tail
  enter := enter
  leave := leave
  front := place q
  prior := events q
  clock n := (fit q n).1
  order n := (fit q n).2
  back := place r 20524
  cost := (fit r 20524).1

theorem scheduled_actions (cpu : XSt) (setup : ServicePilotProbeBoot.Plan)
    (inputs : Controller.Inputs) (tail : Nat → UInt8) (enter leave : Bool) (q r : List Pulse) :
    (schedule cpu setup inputs tail enter leave q r).actions = events q ++ events r := by
  exact congrArg (events q ++ ·) (fit r 20524).2

#print axioms fit
#print axioms unchanged
#print axioms scheduled_actions

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
