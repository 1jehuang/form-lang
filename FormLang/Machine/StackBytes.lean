import FormLang.Machine.Object

namespace FormLang.Machine.StackBytes
open FormLang.Machine.Proc

def cell (sp : Word) (n i : Nat) : Word :=
  sp - UInt64.ofNat (8*n) + UInt64.ofNat (8*i)

theorem separate (sp : Word) {n i j : Nat} (hn : n ≤ 27) (hi : i ≤ n) (hj : j ≤ n)
    (h : i ≠ j) : ∀ k < 8, ∀ l < 8,
    cell sp n i + UInt64.ofNat k ≠ cell sp n j + UInt64.ofNat l := by
  intro k hk l hl e
  simp only [cell, UInt64.add_assoc, ← UInt64.ofNat_add] at e
  have same := congrArg (fun x : Word => x - (sp - UInt64.ofNat (8*n))) e
  simp only [UInt64.add_comm (sp - _), UInt64.add_sub_cancel] at same
  have eq := congrArg UInt64.toNat same
  change (8*i+k) % 2^64 = (8*j+l) % 2^64 at eq
  omega

theorem top (sp : Word) (n : Nat) : cell sp n n = sp := UInt64.sub_add_cancel _ _

theorem spill (sp : Word) (i : Nat) : sp - 216 + 104 + FormLang.Machine.Obj.disp i = cell sp 27 i := by
  unfold Obj.disp cell
  rw [UInt64.add_assoc, UInt64.add_comm 104, UInt64.sub_add_cancel]
  rfl

theorem read_write_cell (m : RAM) (sp v : Word) {n i j : Nat}
    (hn : n ≤ 27) (hi : i ≤ n) (hj : j ≤ n) (h : i ≠ j) :
    readLE (writeLE m (cell sp n i) v 8) (cell sp n j) 8 = readLE m (cell sp n j) 8 :=
  read_write_away _ _ _ _ _ _ (separate sp hn hi hj h)

theorem read_update (m : RAM) (sp v : Word) {n i j : Nat}
    (hn : n ≤ 27) (hi : i ≤ n) (hj : j ≤ n) :
    readLE (writeLE m (cell sp n i) v 8) (cell sp n j) 8 =
      if i = j then v else readLE m (cell sp n j) 8 := by
  split
  · subst j
    exact read_write_q _ _ _
  · exact read_write_cell m sp v hn hi hj ‹i ≠ j›

theorem separate_return (sp : Word) {n i : Nat} (hn : n ≤ 27) (hi : i < n) :
    ∀ k < 8, ∀ l < 8, cell sp n i + UInt64.ofNat k ≠ sp + UInt64.ofNat l := by
  simpa only [top] using separate sp hn (Nat.le_of_lt hi) (Nat.le_refl n) (Nat.ne_of_lt hi)

theorem read_return (m : RAM) (sp v : Word) {n i : Nat} (hn : n ≤ 27) (hi : i < n) :
    readLE (writeLE m (cell sp n i) v 8) sp 8 = readLE m sp 8 :=
  read_write_away _ _ _ _ _ _ (separate_return sp hn hi)

end FormLang.Machine.StackBytes
