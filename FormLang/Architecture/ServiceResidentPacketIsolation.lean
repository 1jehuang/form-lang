import FormLang.Architecture.ServiceResidentPacketOperands
import FormLang.Architecture.ServiceResidentPacketResult

namespace FormLang.Architecture.ServiceResidentWitnessElf.Packet
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (slotLayout outer inner start octet)
open Gate (S)

/-- A strict prefix leaves at least one checked instruction in the trail. -/
theorem Result.safe {x y i} (p : Result x y i) {k v}
    (runV : run k (entry x) = some v) (more : k < ticks x i) : Safe i v := by
  have rest := ((p.cut k).2.2 v runV).2.2
  rw [← Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt more), Trail] at rest
  exact rest.1

/-- Operand addresses in the resident projection, not backing cell extents. -/
theorem Result.read {x y i} (p : Result x y i) (hi : i < 16) {k v}
    (runV : run k (entry x) = some v) (more : k < ticks x i) {op n a}
    (f : fetch v.cpu.m.mem v.pc = some (op,n)) (rd : address v op n = some a) :
    ((op = .serial ∧ a = 0x11b400) ∨ (op ≠ .serial ∧
      (a = start i ∨ a = start i + 1 ∨ a = start i + 2 ∨ a = start i + 11 ∨
       a = start i + 13 ∨ a = start i + 14))) ∧
    ∀ j, i ≠ j → ¬(start j ≤ a ∧ a < start j + 271) := by
  have _owner := hi -- Slot separation itself holds without the resident owner bound.
  have h := confined (p.safe runV more) f rd
  refine ⟨h, ?_⟩
  intro j ne
  rcases h with ⟨_,rfl⟩ | ⟨_,offset⟩
  · unfold Admission.start
    omega
  · exact apart ne (by omega)

#print axioms Result.safe
#print axioms Result.read

end FormLang.Architecture.ServiceResidentWitnessElf.Packet
