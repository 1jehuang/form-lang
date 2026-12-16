import FormLang.Architecture.ServiceResidentBusStable
import FormLang.Architecture.ServiceResidentBusEvent

/-! An interleaving invariant at arbitrary cuts. The external memory is the
result of applying only the events so far. The actual memory additionally
contains the writes of exactly the CPU steps that have been taken. -/
namespace FormLang.Architecture.ServiceResidentBus
open BootByteWalk (Bytes)

open ServiceResidentWipe ServiceResidentWipe.Scrub
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf renaming resident → elf
open ServicePilotLiveDecode (bytes)
open ServiceResidentPages (Ready)

variable {w : Backend.X64.XSt} {pc k : Nat} {c ie : Bool} {m n : Bytes} {f : Sense}

theorem next {j u} (ok : cpu w pc ie f m j = some u) :
    cpu w pc ie f m (j+1) = step (ram m) (reader f m) u := by
  unfold cpu at *
  rw [run_add, ok, Option.bind_some, Scrub.run]
  cases step (ram m) (reader f m) u <;> rfl

theorem force (p : Mapped w pc c k) (stable : Stable (bytes w) m) {j u}
    (ok : cpu w pc ie f (bytes w) j = some u) :
    fire f u (ram m u.stores) = (cpu w pc ie f (bytes w) (j+1)).map
      fun v => (v, ram m v.stores) := by
  have now := stable.move p p.text ok
  rw [fire_eq, ← next now, stable.cpu_eq p]

theorem dead {j} (blocked : cpu w pc ie f m j = none) (i : Nat) :
    cpu w pc ie f m (j+i) = none := by
  unfold cpu at *
  rw [run_add,blocked]; rfl

/-- Compose the independent results only for stating the comparison.
The executable does not construct this pair or skip any intermediate store. -/
def merge (a : Bytes × List Hardware.ServiceDma.Reply) (u : S) : Result :=
  (u, ram a.1 u.stores, a.2)

private theorem prepend (e : ServiceResidentDma.Event) (q : List Pulse) (m : Bytes)
    (r : Option S) :
    let a := ServiceResidentDma.run elf [e] m
    let z := ServiceResidentDma.run elf (events q) a.1
    (do let (v,o,l) ← r.map (merge z); pure (v,o,a.2 ++ l)) =
      r.map (merge (ServiceResidentDma.run elf (events (.io e :: q)) m)) := by
  change _ = r.map (merge (ServiceResidentDma.run elf ([e] ++ events q) m))
  rw [ServiceResidentDma.run_append]
  cases r <;> rfl

private theorem evolve (p : Mapped w pc c k) (q : List Pulse) {j u}
    (ok : cpu w pc ie f (bytes w) j = some u) (ready : Ready elf m) (stable : Stable (bytes w) m) :
    ServiceResidentBus.run elf f q u (ram m u.stores) =
      (cpu w pc ie f (bytes w) (j+ticks q)).map (merge (ServiceResidentDma.run elf (events q) m)) := by
  induction q generalizing j u m with
  | nil => rw [ticks,Nat.add_zero,ok]; rfl
  | cons pulse q ih =>
    cases pulse with
    | cpu =>
      rw [ServiceResidentBus.run,force p stable ok,ticks,events,← Nat.add_assoc,Nat.add_right_comm]
      cases eq : cpu w pc ie f (bytes w) (j+1) with
      | none => rw [dead eq]; rfl
      | some v => exact ih eq ready stable
    | io e =>
      have inside := permitted Return.wipeCode (cover p ok).2.1
      let a := ServiceResidentDma.run elf [e] m
      have live : Ready elf a.1 := (ServiceResidentDma.history ready [e]).1
      have same : Stable (bytes w) a.1 := fun i hi => (invariant ready [e] i hi).trans (stable i hi)
      rw [ServiceResidentBus.run,commute ready inside, ticks]
      dsimp only
      rw [ih ok live same]
      exact prepend e q m _

theorem factor (p : Mapped w pc c k) (ie : Bool) (f : Sense) (q : List Pulse) :
    ServiceResidentBus.run elf f q (start pc w.r w.zf w.df ie) (bytes w) =
      (cpu w pc ie f (bytes w) (ticks q)).map (merge (ServiceResidentDma.run elf (events q) (bytes w))) := by
  have z : cpu w pc ie f (bytes w) 0 = some (start pc w.r w.zf w.df ie) := rfl
  have h := evolve p q z p.ready (fun _ _ => rfl)
  rw [Nat.zero_add] at h
  exact h

#print axioms force
#print axioms factor
end FormLang.Architecture.ServiceResidentBus
