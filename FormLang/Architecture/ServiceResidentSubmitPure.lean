import FormLang.Architecture.ServiceResidentSubmitAttach
import FormLang.Architecture.ServiceResidentInterleave

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

private theorem cpuRun (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply)
    (k : Nat) (v : Done.State) :
    Done.Bus.run x ie st d f (List.replicate k .cpu) v =
      (Done.runAt x ie st d f k v).map (fun u => (u, [])) := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, Done.Bus.run, Done.runAt]
    cases Done.stepAt x ie st d f v with
    | none => rfl
    | some u => exact ih u

/-- Every active CPU prefix in the fixed 64-bit projection retains submission text and frame. -/
theorem starting {ram cpu plan x ie st d f k v} (boot : Startup.Run ram cpu plan x)
    (r : Done.launch x ie st d f k = some (.active v)) :
    Text v.base.m.mem ∧ Enroll.Fabric.Fixed x v := by
  refine ⟨attached (q := List.replicate k .cpu) (ie := ie) (st := st) (d := d)
    (f := f) (rs := []) boot ?_, (Done.Bus.view boot r).fixed⟩
  unfold Done.launch at r
  rw [Done.Bus.execute, Done.Bus.beginAt, cpuRun, r]
  rfl

#print axioms starting
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
