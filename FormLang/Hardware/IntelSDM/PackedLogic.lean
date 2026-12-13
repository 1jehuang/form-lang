import FormLang.Hardware.Avx2Logic

/-! Bit-level register reference, under the normal-completion assumptions of
    Avx2Logic. Intel SDM volume 2, 325383-086US, PAND/PANDN/POR/PXOR entries.
    The opcode decoder is shared and remains a reviewed model assumption.
    Unknown encodings are unsupported, not asserted to fault on hardware. -/
namespace FormLang.Hardware.IntelSDM.PackedLogic
open RegisterFile Avx2Logic

/-- Independent truth functions for one output bit. In particular PANDN
    complements its first explicit source, not the ModR/M source. -/
def bit (g : Gate) (a b : Bool) := match g with
  | .band => a && b
  | .andNot => !a && b
  | .bor => a || b
  | .bxor => a != b

def Reference (s : Vectors) (op : Op) (t : Vectors) :=
  (∀ lane i (hi : i < 64), (t op.dst lane)[i] =
    bit op.gate (s op.a lane)[i] (s op.b lane)[i]) ∧
  ∀ r, r ≠ op.dst → t r = s r

theorem exact_step (s : Vectors) (op : Op) (t : Vectors) :
    Reference s op t ↔ effect s op = t := by
  have bits (lane : Fin 4) (i : Nat) (hi : i < 64) :
      (effect s op op.dst lane)[i] = bit op.gate (s op.a lane)[i] (s op.b lane)[i] := by
    rw [effect_lane]
    cases op.gate <;> simp [eval, bit]
  constructor
  · rintro ⟨dst, frame⟩
    funext r
    by_cases h : r = op.dst
    · subst r; funext lane
      exact BitVec.eq_of_getElem_eq fun i hi => (bits lane i hi).trans (dst lane i hi).symm
    · exact (effect_frame _ _ _ h).trans (frame r h).symm
  · rintro rfl
    exact ⟨bits, effect_frame s op⟩

theorem exact_bytes (f : Features) (bs : List UInt8) (s t : Vectors) :
    execute f s bs = some t ↔ enabled f = true ∧ ∃ op, decode bs = some op ∧ Reference s op t := by
  simp only [execute_iff, exact_step]

/-- Sequential relation, including the values observed after each write
    when later operands alias earlier destinations. -/
def Trace : List Op → Vectors → Vectors → Prop
  | [], s, t => s = t
  | op :: rest, s, t => ∃ u, Reference s op u ∧ Trace rest u t

theorem exact_trace (ops : List Op) (s t : Vectors) :
    Trace ops s t ↔ ops.foldl effect s = t := by
  induction ops generalizing s with
  | nil => rfl
  | cons op rest ih => simp [Trace, exact_step, ih]

end FormLang.Hardware.IntelSDM.PackedLogic
