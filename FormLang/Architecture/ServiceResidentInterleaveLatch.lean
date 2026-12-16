import FormLang.Architecture.ServiceResidentInterleaveView

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

def sent (v : State) := (backingState v).sent

/-- In the fixed 64-bit Mask text, IN at 0x11e496 leaves AL pending
until the store at 0x11e497. -/
def latch : State → Option UInt8
  | .before v => Enroll.Fabric.latch v
  | .active s => if s.pc = 0x11e497 then some s.ax.toUInt8 else none
  | .scrub _ _ => none

theorem effect (m : Bytes) (v : State) :
    reads (install m v) = reads v ∧ cursor (install m v) = cursor v ∧
    sent (install m v) = sent v ∧ latch (install m v) = latch v ∧
    erased (install m v) = erased v := by
  cases v with
  | before u => exact (Enroll.Fabric.effect m u).2
  | active | scrub => exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Cut.pending {ram x ie st d f q u rs v} (c : Cut ram x ie st d f q u rs v) :
    reads u = reads v ∧ cursor u = cursor v ∧ sent u = sent v ∧
    latch u = latch v ∧ erased u = erased v := by
  rw [c.state]
  exact effect _ v

theorem source_install (m : Bytes) (v : State) : source (install m v) = blend (source v) m := by
  have h := Enroll.Fabric.source_install m (backingState v)
  cases v <;> exact h

#print axioms effect
#print axioms Cut.pending
#print axioms source_install
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
