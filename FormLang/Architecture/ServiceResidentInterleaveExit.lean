import FormLang.Architecture.ServiceResidentInterleaveLimit
import FormLang.Architecture.ServiceResidentDone

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Actual mixed endpoint in the fixed 64-bit resident projection, before inspection. -/
theorem endpoint {ram cpu plan x ie st d f n t} (boot : Startup.Run ram cpu plan x)
    (a : Limit x ie st d f n t) (q : List Pulse) (cost : ticks q = n) :
    let z := Nonce.Shared.traffic x q
    let u := install z.1 t
    execute x ie st d f q = some (u, z.2) ∧ Terminal u ∧ output x u = output x t ∧
    reads u = reads t ∧ cursor u = cursor t ∧ sent u = sent t ∧
    (output x t ≠ none → memory u = wipe resident z.1 ∧ Cleared (memory u)) := by
  intro z u
  have run : execute x ie st d f q = some (u, z.2) := a.finish q cost
  obtain ⟨r, c, s, _⟩ := effect z.1 t
  have out := output_install x z.1 t
  refine ⟨run, (terminal _ _).mpr a.trace.done, out, r, c, s, ?_⟩
  intro h
  obtain ⟨_, path⟩ := Bus.cut boot run
  exact path.cleared boot (fun eq => h (out.symm.trans eq))

#print axioms endpoint
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
