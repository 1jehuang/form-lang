import FormLang.Architecture.ServiceResidentSubmitObserve
import FormLang.Architecture.ServiceResidentDeclineReset

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open Nonce.Shared (blend)

/-- Device observation at a mutable post-return cut of the fixed 64-bit projection. -/
theorem post_observe {ram cpu plan x} (boot : Startup.Run ram cpu plan x) {t : Done.State}
    (fx : ∀ a, ¬Written a → Done.Bus.memory t a = Prime.image x.m.mem a)
    (eq : ∀ m, Done.Bus.memory (Done.Bus.install m t) = blend (Done.Bus.memory t) m)
    (q : List Pulse) :
    let z := Nonce.Shared.traffic x q
    let m := Done.Bus.memory (Done.Bus.install z.1 t)
    ServiceResidentDma.run resident (events q) (Done.Bus.memory t) = (m,z.2) ∧
    ServiceResidentPages.Ready resident m ∧
    (∀ a, Written a → m a = Done.Bus.memory t a) ∧
    ServiceResidentDma.Separated (m,z.2)
      ((ServiceResidentDma.walks (events q)).foldl (ServiceResidentPages.advance resident)
        (Done.Bus.memory t))
      (Hardware.ServiceDma.run (ServiceResidentDma.requests (events q)) ram) := by
  intro z m
  have initial : blend (Done.Bus.memory t) (Prime.image x.m.mem) = Done.Bus.memory t := by
    funext a
    unfold blend
    split
    · rfl
    · next away => exact (fx a (mt safe_write away)).symm
  have run : ServiceResidentDma.run resident (events q) (Done.Bus.memory t) = (m,z.2) := by
    have comm := Nonce.Shared.commute (Done.Bus.memory t)
      (Prime.pages boot.armed (Prime.Keeps.refl _)) (events q)
    rw [initial] at comm
    unfold m
    rw [eq]
    exact comm
  obtain ⟨outer, ready⟩ := Nonce.original_frame boot fx
  have h := ServiceResidentDma.history ready (events q)
  have sep := ServiceResidentDma.factor (events q) ready (fun _ _ => rfl) outer
  rw [run] at h sep
  refine ⟨run, h.1, ?_, sep⟩
  intro a wrote
  have ok := safe_write wrote
  exact h.2 a ok.1 ok.2

#print axioms post_observe
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
