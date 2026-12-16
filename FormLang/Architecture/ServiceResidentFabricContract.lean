import FormLang.Architecture.ServiceResidentFabricDelivery
import FormLang.Architecture.ServiceResidentFabricCleanHeader
import FormLang.Architecture.ServiceResidentFabricSuffixIO
import FormLang.Architecture.ServiceResidentFabricPrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open ServiceResident.Raw (Receipt)

/-- A single controller launch, before selecting any tapes, schedule or
turn horizon. Each CPU pulse is one projected step, not a physical cycle. -/
structure Contract (ram : Bytes) (x : XSt) : Prop where
  ticksToStop : ∀ st d, ∃ n v, n ≤ 2288023933 ∧ ∀ ie, Limit x ie st d n v
  everyCut : ∀ {ie st d q u rs}, execute x ie st d q = some (u,rs) →
    ∃ v, Cut ram x ie st d q u rs v
  receipt : ∀ {f st d k j ops tag}, Receipt ram x f st d k j ops tag →
    ∀ {ie q u rs}, execute x ie st d q = some (u,rs) → Done u → Output ram x st d j ops tag q u
  after : ∀ {ie st d q u rs}, execute x ie st d q = some (u,rs) → Done u → ∀ p,
    (Fabric.run x ie st d p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → Fabric.run x ie st d p u =
      some (merge (ServiceResidentDma.run resident (events p) (memory u)) u))

theorem contract {ram cpu plan x} (boot : Startup.Run ram cpu plan x) : Contract ram x := by
  have set := Prime.setup boot
  refine ⟨?_,fun r => cut boot r,?_,fun r done p => halted boot r done p⟩
  · intro st d
    obtain ⟨_,_,_,r⟩ := ServiceResident.Raw.run boot.armed
      (fun _ => ⟨plan.scratch,plan.flags,fun _ => .quiet⟩) st d 0 (by decide)
    exact deadline boot (linked boot set r (Nonce.linked boot set r))
  · intro f st d k j ops tag r ie q u rs ok done
    exact output boot (linked boot set r (Nonce.linked boot set r)) ok done

#print axioms contract

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
