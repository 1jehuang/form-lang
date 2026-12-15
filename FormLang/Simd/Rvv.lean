import FormLang.Simd

/-!
Unmasked integer `vv` instructions in the RISC-V V 1.0 OP-V format. Logical
register `r` projects the first four e64 elements of the m2 group beginning
at v(2*r). Assume legal, enabled vector state and normal completion. No
claim about setup, tail elements, faults, timing or any physical processor.
-/
namespace FormLang.Simd.Rvv

private def base : Bin → Nat
  | .add  => 0x02000057
  | .sub  => 0x0a000057
  | .mul  => 0x96002057
  | .band => 0x26000057
  | .bor  => 0x2a000057
  | .bxor => 0x2e000057
  | .shl  => 0x96000057
  | .shr  => 0xa2000057

/-- The binary word emitted by `bootstrap/simd.form`. The first input is
vs2, including for subtraction and the two shifts. -/
def rvword (op : Bin) (d a b : Reg) : Nat :=
  base op + 256 * d.val + 2097152 * a.val + 65536 * b.val

/-- `vmul.vv` (OPMVV) and `vsll.vv` (OPIVV) share funct6, not funct3. -/
def opOf : Nat → Nat → Option Bin
  | 0x00, 0 => some .add
  | 0x02, 0 => some .sub
  | 0x25, 2 => some .mul
  | 0x09, 0 => some .band
  | 0x0a, 0 => some .bor
  | 0x0b, 0 => some .bxor
  | 0x25, 0 => some .shl
  | 0x28, 0 => some .shr
  | _, _ => none

private theorem base_ok (op : Bin) :
    ∃ f6 f3 : Nat, base op = 67108864 * f6 + 33554432 + 4096 * f3 + 0x57 ∧
      f6 < 64 ∧ f3 < 8 ∧ opOf f6 f3 = some op := by
  refine ⟨base op / 67108864, base op / 4096 % 8, ?_⟩
  cases op <;> decide

private theorem split_field {w scale n digit high : Nat}
    (h : w / scale = digit + n * high) (hd : digit < n) :
    w / scale % n = digit ∧ w / (scale * n) = high := by
  rw [← Nat.div_div_eq_div_mul, h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd,
    Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hd, Nat.zero_add]
  exact ⟨rfl, rfl⟩

/-- The full 32-bit bound, opcode, vd, vs2, vs1, vm and operation. -/
theorem rvword_fields (op : Bin) (d a b : Reg) :
    let w := rvword op d a b
    w < 2^32 ∧ w % 128 = 0x57 ∧ w / 128 % 32 = 2 * d.val ∧
      w / 1048576 % 32 = 2 * a.val ∧ w / 32768 % 32 = 2 * b.val ∧
      w / 33554432 % 2 = 1 ∧ opOf (w / 67108864) (w / 4096 % 8) = some op := by
  obtain ⟨f6, f3, hb, h6, h3, hop⟩ := base_ok op
  have width : rvword op d a b < 2^32 := by unfold rvword; omega
  have evenBound (r : Reg) : 2 * r.val < 32 := by omega
  have packed : rvword op d a b / 1 = 0x57 + 128 * (2 * d.val + 32 * (f3 +
      8 * (2 * b.val + 32 * (2 * a.val + 32 * (1 + 2 * f6))))) := by
    rw [Nat.div_one, rvword]
    omega
  obtain ⟨hc, w7⟩ := split_field packed (by decide)
  obtain ⟨hd, w12⟩ := split_field w7 (evenBound d)
  obtain ⟨hf3, w15⟩ := split_field w12 h3
  obtain ⟨hvs1, w20⟩ := split_field w15 (evenBound b)
  obtain ⟨hvs2, w25⟩ := split_field w20 (evenBound a)
  obtain ⟨hm, hf6⟩ := split_field w25 (by decide)
  rw [Nat.div_one] at hc
  refine ⟨width, hc, hd, hvs2, hvs1, hm, ?_⟩
  rw [← hop]
  congr 1

private def group (v : Nat) : Option Reg :=
  if h : v % 2 = 0 ∧ v / 2 < 16 then some ⟨v / 2, h.2⟩ else none

private theorem group_even (r : Reg) : group (2 * r.val) = some r := by
  simp [group, r.isLt]

/-- Decode just this subset, excluding masked operations and odd group starts. -/
def decode (w : Nat) : Option Instr :=
  if w < 2^32 ∧ w % 128 = 0x57 ∧ w / 33554432 % 2 = 1 then do
    let op ← opOf (w / 67108864) (w / 4096 % 8)
    let d ← group (w / 128 % 32)
    let a ← group (w / 1048576 % 32)
    let b ← group (w / 32768 % 32)
    return .bin op d a b
  else none

theorem roundtrip (op : Bin) (d a b : Reg) :
    decode (rvword op d a b) = some (.bin op d a b) := by
  obtain ⟨hw, hc, hd, ha, hb, hm, hop⟩ := rvword_fields op d a b
  simp [decode, hw, hc, hm, hop, hd, ha, hb, group_even]

/-- Inputs, not facts inferred from the instruction. `enabled` includes
permission to execute vector instructions and a legal vtype. -/
structure Config where
  enabled : Bool
  vlen : Nat
  sew : Nat
  lmul : Nat
  vl : Nat
  vstart : Nat

def Config.ready (c : Config) : Prop :=
  c.enabled = true ∧ 128 ≤ c.vlen ∧ c.sew = 64 ∧ c.lmul = 2 ∧ c.vl = 4 ∧ c.vstart = 0

instance (c : Config) : Decidable c.ready := by unfold Config.ready; infer_instance

/-- Model only the active lanes, reading both groups before writing vd.
`none` is outside the model, not a prediction of a hardware trap. -/
def execute (c : Config) (regs : Regs) (w : Nat) : Option Regs :=
  if c.ready then
    match decode w with
    | some (.bin op d a b) =>
      some (Hardware.RegisterFile.put regs d (fun i => op.eval (regs a i) (regs b i)))
    | _ => none
  else none

theorem execute_rvword (s : State) {c : Config} (h : c.ready) (op : Bin) (d a b : Reg) :
    execute c s.regs (rvword op d a b) = (step s (.bin op d a b)).map State.regs := by
  rw [execute, ite_eq_left h, roundtrip]
  rfl

/-- All four lanes, including d = a, d = b, a = b and d = a = b. -/
theorem rvword_lane (s : State) {c : Config} (h : c.ready) (op : Bin) (d a b : Reg) (i : Lane) :
    (execute c s.regs (rvword op d a b)).map (fun regs => regs d i) =
      some (op.eval (s.regs a i) (s.regs b i)) := by
  rw [execute_rvword s h, Option.map_map]
  exact bin_lane s op d a b i

/-- The guard checks addresses, not whether RAM has been provisioned.
Only RAM words within this four-word span need to be available. -/
theorem guard_iff_mapped (m : Mem) (p : Nat)
    (available : ∀ i : Lane, Ram (p + i.val) → (m (p + i.val)).isSome = true) :
    (p < 16777213 ∧ (p < 4093 ∨ 4093 ≤ p - 515)) ↔ Mapped m p := by
  rw [mapped_iff]
  constructor
  · intro h
    exact ⟨by omega, fun i => available i (by unfold Ram; omega)⟩
  · rintro ⟨h, _⟩
    omega

/-- Unsigned RV64 comparisons agree with the Nat guard. The subtract is
reached only at or above 4093, so it cannot underflow there. -/
theorem word_guard_iff_mapped (m : Mem) (p : Word)
    (available : ∀ i : Lane, Ram (p.toNat + i.val) → (m (p.toNat + i.val)).isSome = true) :
    (p < 16777213 ∧ (p < 4093 ∨ 4093 ≤ p - 515)) ↔ Mapped m p.toNat := by
  rw [← guard_iff_mapped m _ available]
  simp only [BitVec.lt_def, BitVec.le_def]
  change (p.toNat < 16777213 ∧ (p.toNat < 4093 ∨ 4093 ≤ (p - 515).toNat)) ↔ _
  by_cases h : p.toNat < 4093
  · simp [h]
  · have hp : 515 ≤ p := by
      rw [BitVec.le_def]
      change 515 ≤ p.toNat
      omega
    rw [BitVec.toNat_sub_of_le hp]
    rfl

end FormLang.Simd.Rvv
