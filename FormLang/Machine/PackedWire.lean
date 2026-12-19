import FormLang.Machine.VectorCheck

namespace FormLang.Machine.PackedWire
open Stage2 Backend.Rv64

private theorem encoder (n : Nat) : (fun w => le w n) = Wire.le n := by
  funext w
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    have shift (i : Nat) : w >>> (8 * (i + 1)) = (w / 256) >>> (8 * i) := by
      simp only [Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add]
    rw [Wire.le, ← ih]
    simp only [le, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [shift]
    apply UInt8.toNat_inj.mp
    exact Nat.mod_mod w 256

theorem pack {ws : List Nat} (f : Wire.Fits ws) :
    Stage2.HostPacking.pack 8 ws = some (ws.flatMap (Wire.le 8)) := by
  apply HostPacking.pack_exact.mpr
  exact ⟨by decide, f, congrArg ws.flatMap (encoder 8).symm⟩

theorem read {ws : List Nat} {bs : Stage2.Artifact.Bytes}
    (h : Stage2.HostPacking.pack 8 ws = some bs) :
    Wire.words bs = some ws ∧ Wire.Fits ws ∧ ws.flatMap (Wire.le 8) = bs := by
  have f : Wire.Fits ws := (HostPacking.pack_exact.mp h).2.1
  have eq := Option.some.inj ((pack f).symm.trans h)
  exact ⟨eq ▸ Wire.words_complete f, f, eq⟩

end FormLang.Machine.PackedWire
