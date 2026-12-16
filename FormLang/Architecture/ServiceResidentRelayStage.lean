import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)
/-- The endpoint of an intake trail is either the entry to the generated
scheduler or a return path over the same modified RAM. -/
inductive Target (x : XSt) (st d : Status) (f : Mask.Supply) : S → Prop where
  | probe {t} : t.pc = 0x11ec40 → Target x st d f t
  | failure {t v} : t.pc = 0x11e450 → Mask.Trail st d 9 t v →
      Done.End x st d f t 9 v false → Target x st d f t

/-- Evidence only. The runner uses none of these paths to decide what to do. -/
inductive At (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) : State → Prop where
  | front {n t} : Done.launch x ie st d f n = some t →
      (∀ s, t = .active s → s.pc ≠ 0x11e4c0) → At x ie st d f t
  | row {n s t} : Submit.Trail st d n s t → Target x st d f t →
      Enroll.Fabric.Fixed x s → At x ie st d f (.active s)
  | back {n s v} : Mask.Trail st d (n+1) s v → v.pc = 0x1003da →
      Enroll.Fabric.Fixed x s → ServiceResidentBus.Certified (machine v) 0x1003da false 20523 → At x ie st d f (.active s)
  | wipe {s w} : Done.Bus.Reached x ie st d f (.scrub s w) → At x ie st d f (.scrub s w)

theorem cpu_add (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n k : Nat) (s : State) :
    cpu x ie st d f (n+k) s = (cpu x ie st d f n s).bind (cpu x ie st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add,cpu]; rfl
  | succ n ih =>
    rw [Nat.succ_add,cpu,cpu]
    cases step x ie st d f s with
    | none => rfl
    | some t => exact ih t

theorem count (n : Nat) : ticks (List.replicate n .cpu) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,ticks,ih]

#print axioms Target
#print axioms At
#print axioms cpu_add
#print axioms count

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
