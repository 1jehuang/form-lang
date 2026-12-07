import FormLang.Hardware.Xps388H

/-! What can be proved without inventing undocumented timing parameters? -/
namespace FormLang.Hardware.Xps388H

/-- Every pair of distinct binaries permits either strict ordering in the raw
host inventory model. No claim that every such world is physically realizable. -/
theorem no_inventory_ranking (cpu : Cpu) (a b : List UInt8) (different : a ≠ b) :
    ¬ Guaranteed (fun w => w.cycles cpu a ≤ w.cycles cpu b) := by
  intro h
  have bad := h ⟨fun _ _ => false, fun _ x => if x = a then 2 else 1⟩
  simp [Ne.symm different] at bad

/-- Universally justified bounds suffice for a comparison; a measured batch
is not a proof of either premise. -/
theorem faster_of_bounds (cpu : Cpu) (a b : List UInt8) (hi lo : Nat)
    (upper : Guaranteed (fun w => w.cycles cpu a ≤ hi))
    (lower : Guaranteed (fun w => lo ≤ w.cycles cpu b)) (gap : hi < lo) :
    Guaranteed (fun w => w.cycles cpu a < w.cycles cpu b) :=
  fun w => Nat.lt_of_le_of_lt (upper w) (Nat.lt_of_lt_of_le gap (lower w))
end FormLang.Hardware.Xps388H
