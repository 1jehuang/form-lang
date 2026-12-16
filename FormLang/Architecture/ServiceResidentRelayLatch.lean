import FormLang.Architecture.ServiceResidentRelayDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- AL immediately after packet data IN (payload, low length, high length).
Status INs instead advance to testError and do not latch packet bytes. -/
def latch : State → Option UInt8
  | .active s =>
    if s.pc = 0x11e50d ∨ s.pc = 0x11e788 ∨ s.pc = 0x11e7b5 then some s.ax.toUInt8
    else Done.Bus.latch (.active s)
  | v => Done.Bus.latch v

theorem effect (m : BootByteWalk.Bytes) (v : State) :
    Done.reads (install m v) = Done.reads v ∧ Done.cursor (install m v) = Done.cursor v ∧
    Done.Bus.sent (install m v) = Done.Bus.sent v ∧ latch (install m v) = latch v ∧
    Done.Bus.erased (install m v) = Done.Bus.erased v := by
  cases v with
  | active => exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  | before | scrub => exact Done.Bus.effect m _

theorem terminal (m : BootByteWalk.Bytes) (v : State) : Terminal (install m v) ↔ Terminal v := by
  cases v with
  | active | scrub => rfl
  | before u => exact Done.Bus.terminal m (.before u)

#print axioms latch
#print axioms effect
#print axioms terminal
end FormLang.Architecture.ServiceResidentWitnessElf.Relay
