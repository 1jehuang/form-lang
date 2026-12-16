import FormLang.Architecture.ServiceResidentSharedStep
import FormLang.Architecture.ServiceResidentSharedMemory
import FormLang.Architecture.ServiceResidentSharedEvent
import FormLang.Architecture.ServiceResidentSharedAppend
import FormLang.Architecture.ServiceResidentFrontFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

variable {ram cpu plan x ie st d v}

private theorem prepend (e : ServiceResidentDma.Event) (q : List Pulse) (m : Bytes)
    (r : Option State) :
    let a := ServiceResidentDma.run resident [e] m
    let z := ServiceResidentDma.run resident (events q) a.1
    (do let (u,l) ← r.map (merge z); pure (u,a.2 ++ l)) =
      r.map (merge (ServiceResidentDma.run resident (events (.io e :: q)) m)) := by
  change _ = r.map (merge (ServiceResidentDma.run resident ([e] ++ events q) m))
  rw [ServiceResidentDma.run_append]
  cases r <;> rfl

/-- Resume from a reachable controller state with an arbitrary ready
external image. In particular, every earlier table mark is retained. -/
theorem evolve (boot : Startup.Run ram cpu plan x) (a : Reached x ie st d v)
    {m : Bytes} (h : ServiceResidentPages.Ready resident m) (q : List Pulse) :
    Shared.run x ie st d q (install m v) = (runAt x ie st d (ticks q) v).map
      (merge (ServiceResidentDma.run resident (events q) m)) := by
  induction q generalizing v m with
  | nil => rfl
  | cons p q ih =>
    cases p with
    | cpu =>
      rw [Shared.run,tick boot a,ticks,events,runAt]
      cases step : stepAt x ie st d v with
      | none => rfl
      | some u => exact ih (a.next boot step) h
    | io e =>
      have live := (ServiceResidentDma.history h [e]).1
      rw [Shared.run, memory a, Shared.commute _ h, ticks]
      dsimp only
      rw [twice,absorb,ih a live]
      exact prepend e q m _

/-- Exact equality, including failure. Moving an instruction across a checked
transfer or a whole walk can change neither final RAM nor ordered replies. -/
theorem factor (boot : Startup.Run ram cpu plan x) (ie : Bool) (st d : Status) (q : List Pulse) :
    execute x ie st d q = (launch x ie st d (ticks q)).map (merge (traffic x q)) := by
  have start : Reached x ie st d (.prior (.setup (Prime.start x))) := .setup (n := 0) rfl
  have path := evolve boot start (Prime.pages boot.armed (.refl _)) q
  rw [start_eq boot] at path
  exact path

#print axioms evolve
#print axioms factor
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
