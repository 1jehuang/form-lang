import FormLang.Architecture.ServicePlatformSerialBudget
import FormLang.Architecture.ServicePlatformSerialPacket

namespace FormLang.Architecture.ServicePlatformSerialCosts
open Backend.X64 Backend.X64ShippedAccept
open ServicePlatformSerialBudget (Costs)
open ServicePlatformQueue (cursor)

theorem move {lsr j n l i} (c : Costs lsr j n l i) {other : Nat → Nat}
    (agree : ∀ k, k < j → (BootSerialReturn.thre (lsr k) ↔ BootSerialReturn.thre (other k))) :
    Costs other j n l i := by
  obtain ⟨B,a,d,ha,hd,hj,prices⟩ := c
  have dj := Nat.le_trans (Nat.le_add_right d _) (ServicePlatformConsole.bounds hj).1
  have ad := Nat.le_trans (Nat.le_add_right a _) (ServicePlatformConsole.bounds hd).1
  exact ⟨B,a,d,
    ServicePlatformSerialPacket.move ha (fun k _ h => agree k (Nat.lt_of_lt_of_le h (Nat.le_trans ad dj))),
    ServicePlatformSerialPacket.move hd (fun k _ h => agree k (Nat.lt_of_lt_of_le h dj)),
    ServicePlatformSerialPacket.move hj (fun k _ => agree k), prices⟩

theorem available {lsr B j} (c : cursor lsr B 0 Backend.X64StagedRun.wire = some j) :
    ∃ n l i, Costs lsr j n l i := by
  change cursor lsr B 0 (Receipt.line 0x201000 1 42 ++
    (Receipt.line 0x202000 1 255 ++ Receipt.banner true)) = some j at c
  rw [ServicePlatformQueue.append, Option.bind_eq_some_iff] at c
  obtain ⟨a,ha,rest⟩ := c
  rw [ServicePlatformQueue.append, Option.bind_eq_some_iff] at rest
  obtain ⟨d,hd,hj⟩ := rest
  exact ⟨715 + 3*a,716 + 3*(d-a),173 + 3*(j-d),B,a,d,ha,hd,hj,rfl,rfl,rfl⟩

#print axioms move
#print axioms available
end FormLang.Architecture.ServicePlatformSerialCosts
