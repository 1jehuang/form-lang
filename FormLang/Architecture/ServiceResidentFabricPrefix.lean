import FormLang.Architecture.ServiceResidentFabricPhase
import FormLang.Architecture.ServiceResidentEnrollOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Byte pending between IN and MOV in the fixed resident projection. -/
def latch : State → Option UInt8
  | .prior v => v.latch
  | .header s =>
    if s.pc = 0x11e2a9 ∨ s.pc = 0x11e304 ∨ s.pc = 0x11e34f then some s.ax.toUInt8 else none
  | .refusal _ _ => none

theorem effect (m : Bytes) (v : State) :
    (Done (install m v) ↔ Done v) ∧ reads (install m v) = reads v ∧
    cursor (install m v) = cursor v ∧ (install m v).sent = v.sent ∧
    latch (install m v) = latch v ∧ erased (install m v) = erased v := by
  cases v with
  | prior u =>
    cases u with
    | prior h => cases h <;> exact ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩
    | intake | refusal => exact ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩
  | header | refusal => exact ⟨Iff.rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem source_install (m : Bytes) (v : State) : source (install m v) = blend (source v) m := by
  cases v with
  | prior u =>
    cases u with
    | prior h => cases h <;> exact Nonce.Shared.image m _
    | intake | refusal => exact Nonce.Shared.image m _
  | header | refusal => exact Nonce.Shared.image m _

#print axioms effect
#print axioms source_install
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
