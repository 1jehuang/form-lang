import FormLang.Architecture.ServiceResidentMaskContract

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem cpuRun (x : XSt) (ie : Bool) (st d : Status) (n : Nat) (v : Enroll.State) :
    Enroll.Fabric.run x ie st d (List.replicate n .cpu) v =
      (Enroll.runAt x ie st d n v).map (fun u => (u, [])) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, Enroll.Fabric.run, Enroll.runAt]
    cases Enroll.stepAt x ie st d v with
    | none => rfl
    | some u => exact ih u

/-- CPU pulses preserve the exact projected header state and produce no replies. -/
theorem plain {x ie st d n s} (a : Enroll.launch x ie st d n = some (.header s)) :
    Enroll.Fabric.execute x ie st d (List.replicate n .cpu) = some (.header s, []) := by
  unfold Enroll.launch at a
  rw [Enroll.Fabric.execute, cpuRun, a]
  rfl

#print axioms plain

end FormLang.Architecture.ServiceResidentWitnessElf.Done
