import FormLang.Architecture.ServiceResidentInterleaveActions
import FormLang.Architecture.ServiceResidentInterleaveAppend
import FormLang.Architecture.ServiceResidentInterleaveView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f}

/-- An internal proof boundary. No extra condition on offered device
requests, status samples or interrupt supplies occurs in this law. -/
def Compatible (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) :=
  ∀ {v}, Reached x ie st d f v → ∀ m : Bytes,
    stepAt x ie st d f (install m v) = (stepAt x ie st d f v).map (install m)

private theorem prepend (e : ServiceResidentDma.Event) (q : List Pulse) (m : Bytes)
    (r : Option State) :
    let a := ServiceResidentDma.run resident [e] m
    let z := ServiceResidentDma.run resident (events q) a.1
    (do let (u,l) ← r.map (merge z); pure (u,a.2 ++ l)) =
      r.map (merge (ServiceResidentDma.run resident (events (.io e :: q)) m)) := by
  change _ = r.map (merge (ServiceResidentDma.run resident ([e] ++ events q) m))
  rw [ServiceResidentDma.run_append]
  cases r <;> rfl

/-- All interleavings from an already reached CPU reference, without
normalizing the actual external image or forgetting failed steps. -/
theorem Compatible.evolve (law : Compatible x ie st d f) (boot : Startup.Run ram cpu plan x)
    {v} (a : Reached x ie st d f v) {m : Bytes} (h : ServiceResidentPages.Ready resident m)
    (q : List Pulse) : Bus.run x ie st d f q (install m v) = (runAt x ie st d f (ticks q) v).map
      (merge (ServiceResidentDma.run resident (events q) m)) := by
  induction q generalizing v m with
  | nil => rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      rw [Bus.run,law a,ticks,events,runAt]
      cases step : stepAt x ie st d f v with
      | none => rfl
      | some u => exact ih (a.next boot step) h
    | io e =>
      have live := (ServiceResidentDma.history h [e]).1
      rw [Bus.run, memory_install boot a, Nonce.Shared.commute _ h, ticks]
      dsimp only
      rw [twice,absorb,ih a live]
      exact prepend e q m _

/-- Induct over pulses, retaining the checked response sequence. -/
theorem Compatible.factor (law : Compatible x ie st d f) (boot : Startup.Run ram cpu plan x)
    (q : List Pulse) : execute x ie st d f q =
      (launch x ie st d f (ticks q)).map (merge (Nonce.Shared.traffic x q)) := by
  have start : Reached x ie st d f (beginAt x) := .before (n := 0) rfl
  have path := law.evolve boot start (Prime.pages boot.armed (.refl _)) q
  have eq : install (Prime.image x.m.mem) (beginAt x) = beginAt x :=
    congrArg (fun t => State.before (.prior t)) (Nonce.Shared.start_eq boot)
  rw [eq] at path
  exact path

#print axioms Compatible.evolve
#print axioms Compatible.factor

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
