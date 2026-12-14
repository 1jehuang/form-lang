import FormLang.Experiments.MatrixReads

namespace FormLang.MatrixEscape

open MatrixReads MyersUnary

/-- One single-result gate per strictly lower triangular position. -/
abbrev Slot (m : Nat) := (i : Fin m) × Fin i.val

def slots (m : Nat) : List (Slot m) :=
  (List.finRange m).flatMap fun i => (List.finRange i.val).map (Sigma.mk i)

theorem covered {m : Nat} (s : Slot m) : s ∈ slots m := by
  obtain ⟨i,j⟩ := s
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr ⟨j, List.mem_finRange _, rfl⟩⟩

variable {m : Nat} {n : Fin m → Nat}

/-- Unbounded fan-in: the two byte bundles are direct input wires. The primitive
computes the Levenshtein recurrence internally, not a sequence of charged gates. -/
def bank (x : Input n) (s : Slot m) : Nat :=
  distance (word x s.1) (word x ⟨s.2.val, Nat.lt_trans s.2.isLt s.1.isLt⟩)

/-- Static output routing, with free fan-out and a zero literal. -/
def route (w : Slot m → Nat) : Matrix m := fun i j =>
  if h : j.val < i.val then w ⟨i, ⟨j.val,h⟩⟩
  else if k : i.val < j.val then w ⟨j, ⟨i.val,k⟩⟩ else 0

theorem correct (x : Input n) : route (bank x) = target x := by
  funext i j
  unfold route target
  split
  · rfl
  split
  · exact symmetric (word x j) (word x i)
  have : i = j := Fin.ext (by omega)
  subst j
  exact ((MyersState.distance_eq_zero_iff _ _).mpr rfl).symm

/-- A universal bound over libraries and tariffs must also hold for this
unit tariff. Input queries are not charged separately in this gate model. -/
theorem escape72 :
    (∀ x : Input shape72, route (bank x) = target x) ∧
    (slots 72).length = 2556 ∧ (slots 72).length < 12242 := by
  have size : (slots 72).length = 2556 := by
    simp only [slots, List.length_flatMap,
      List.length_map, List.length_finRange]
    decide
  exact ⟨correct, size, by rw [size]; decide⟩

end FormLang.MatrixEscape
