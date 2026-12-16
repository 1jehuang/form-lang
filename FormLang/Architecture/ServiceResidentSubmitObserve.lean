import FormLang.Architecture.ServiceResidentSubmitMixed
import FormLang.Architecture.ServiceResidentInterleaveObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open ServiceResidentWipe ServiceResidentBus
open Nonce.Shared (backing fill blend)
open Enroll.Fabric (overlay)
open BootByteWalk (Bytes)

/-- Chronological device observation from any fixed 64-bit resident CPU image. -/
theorem observe {ram cpu plan x} (boot : Startup.Run ram cpu plan x) {s : S}
    (fixed : Enroll.Fabric.Fixed x s) (q : List Pulse) :
    let z := Nonce.Shared.traffic x q
    let m := Prime.image (overlay z.1 s).base.m.mem
    ServiceResidentDma.run resident (events q) (Prime.image s.base.m.mem) = (m,z.2) ∧
    ServiceResidentPages.Ready resident m ∧
    (∀ a, Written a → m a = Prime.image s.base.m.mem a) ∧
    ServiceResidentDma.Separated (m,z.2)
      ((ServiceResidentDma.walks (events q)).foldl (ServiceResidentPages.advance resident)
        (Prime.image s.base.m.mem))
      (Hardware.ServiceDma.run (ServiceResidentDma.requests (events q)) ram) := by
  intro z m
  have initial : blend (Prime.image s.base.m.mem) (Prime.image x.m.mem) = Prime.image s.base.m.mem := by
    funext a
    unfold blend
    split
    · rfl
    · next away => exact (fixed a (mt safe_write away)).symm
  have run : ServiceResidentDma.run resident (events q) (Prime.image s.base.m.mem) = (m,z.2) := by
    have eq := Nonce.Shared.commute (Prime.image s.base.m.mem)
      (Prime.pages boot.armed (Prime.Keeps.refl _)) (events q)
    rw [initial] at eq
    unfold m
    rw [image]
    exact eq
  obtain ⟨outer, ready⟩ := Nonce.original_frame boot fixed
  have h := ServiceResidentDma.history ready (events q)
  have sep := ServiceResidentDma.factor (events q) ready (fun _ _ => rfl) outer
  rw [run] at h sep
  refine ⟨run, h.1, ?_, sep⟩
  intro a wrote
  have ok := safe_write wrote
  exact h.2 a ok.1 ok.2

#print axioms observe
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
