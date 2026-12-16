import FormLang.Architecture.ServiceResidentDeclineReset
import FormLang.Architecture.ServiceResidentSubmitSegment

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Nonce.Shared (blend)

/-- Terminal refusal in the fixed 64-bit projection wipes exactly the marked RAM. -/
theorem erased {ram cpu plan x st d f s v} (boot : Startup.Run ram cpu plan x)
    (e : Done.End x st d f s 9 v false) (fixed : Enroll.Fabric.Fixed x v) (q : List Pulse) :
    let z := Nonce.Shared.traffic x q
    let t := Done.Bus.install z.1 (.scrub v (Done.last v false))
    Done.Bus.memory t = wipe resident z.1 ∧ Cleared (Done.Bus.memory t) ∧
      Done.Bus.output x t = some (0xf4, Scrub.codeFor false) := by
  have path : Done.Bus.Reached x false st d f (.scrub v (Done.last v false)) :=
    .scrub fixed ⟨⟨false, e.map.toMapped⟩, Scrub.cost false, (e.map.steps false).done⟩
  have ready := Prime.pages boot.armed (Prime.Keeps.refl _)
  intro z t
  suffices eq : Done.Bus.memory t = wipe resident z.1 by
    rw [eq]
    exact ⟨rfl, ServiceResidentWipe.cleared Return.wipeCode _, e.out⟩
  unfold t
  rw [Done.Bus.memory_install boot path]
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode]
  unfold blend
  by_cases h : Written a
  · have wiped : Done.Bus.memory (.scrub v (Done.last v false)) =
        wipe resident (ServicePilotLiveDecode.bytes (machine v)) := e.wiped
    rw [ite_eq_left (safe_write h), wiped, ServiceResidentWipe.exact Return.wipeCode,
      ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h]
  split
  · next safe => exact (path.fixed boot a h).trans (invariant ready (events q) a safe).symm
  · rfl

#print axioms erased
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
