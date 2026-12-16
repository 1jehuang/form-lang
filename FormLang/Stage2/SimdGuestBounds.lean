import FormLang.Stage2.SimdGuestFrame

/-! Consequences of an admitted, staged reservation for **all** source loops.
The table's final entry is live. It is below even the first marker store. -/
namespace FormLang.Stage2.SimdGuest
open Simd.Relocation Simd.Relocation.VectorPlan SelfHost Backend.Rv64

variable {p : List Row} {raw : List Nat} {m m' : Nat → Nat} {i k : Nat} {r : Row} {v : Plan}

theorem Tables.frame (t : Tables m) (h : ∀ a, 8950000 ≤ a → a < 8950500 → m' a = m a) :
    Tables m' := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j hj; rw [h _ (by omega) (by omega), t.vd j hj]
  · intro j hj; rw [h _ (by omega) (by omega), t.vs2 j hj]
  · intro j hj; rw [h _ (by omega) (by omega), t.vs1 j hj]
  · intro j hj; rw [h _ (by omega) (by omega), t.rs1 j hj]
  all_goals rw [h _ (by decide) (by decide)]
  · exact t.add
  · exact t.sub
  · exact t.mul
  · exact t.band
  · exact t.bor
  · exact t.bxor
  · exact t.shl
  · exact t.shr

theorem table_length (p : List Row) : (nativeTable p).length = (reserve p).length + 1 := by
  simp [nativeTable, Reloc.layout]

theorem at_cell {a w : Nat} {xs : List Nat} (data : At m a xs) (hit : xs[i]? = some w) :
    m (a + i) = w := by
  obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp hit
  exact (data i hi).trans eq

namespace Input
variable (h : Input p raw)
include h

theorem header : Header p raw (tableState (nativeTable p)) :=
  header_of_scalar h.scalar (table_layout p) h.valid h.capacity

theorem groups_ok : 0 < groups p ∧ groups p ≤ 16 := by
  obtain ⟨n, tail, rfl, lo, hi, _⟩ := h.valid
  exact ⟨lo, hi⟩

theorem reserve_le : (reserve p).length ≤ 16384 := (h.valid.capacities h.capacity).2.2.2.2.1

theorem space : tableBase p raw + (nativeTable p).length ≤ 8900000 := by
  have lens := h.valid.capacities h.capacity
  have := h.capacity
  rw [tableBase, bodyBase, imageBase, table_length, h.scalar.size.1]
  omega

theorem offset_le (i : Nat) : offset p i + 1 ≤ raw.length := by
  rw [h.scalar.size.1, offset, offset, List.take_length]
  apply Nat.add_le_add_right
  refine Nat.le.intro (k := ((p.drop i).map Row.words).sum) ?_
  rw [← List.sum_append, ← List.map_append, List.take_append_drop]

theorem words_pos (src : p[i]? = some r) : 0 < r.words := by
  cases r with
  | scalar ins =>
    have ne : ins ≠ .basic .fence := by
      rintro rfl
      exact h.valid.no_fence (List.mem_iff_getElem?.mpr ⟨_, src⟩)
    have check := h.scalar.scalar (table_layout p) src ne
    rw [table_scalar (table_layout p) src] at check
    exact check.1.1
  | vector v => simpa only [Row.words, Plan.patch_length] using v.width_pos

/-- Rebase every absolute table entry onto the input's actual fourth span. -/
theorem layout (entries : At m (tableBase p raw) (nativeTable p)) :
    SysReloc.Table (reserve p) NativePass.payload ⟨fun _ => tableBase p raw, m⟩ ∧
      tableBase p raw + (reserve p).length < 8900000 := by
  refine ⟨SysReloc.table_of_layout entries, ?_⟩
  have room := h.space
  rw [table_length] at room; omega

theorem table_at (entries : At m (tableBase p raw) (nativeTable p)) (hi : i ≤ p.length) :
    m (tableBase p raw + oldPC p i) = 5248000 + offset p i :=
  table_entry (h.layout entries).1 hi

theorem table_vector (entries : At m (tableBase p raw) (nativeTable p))
    (src : p[i]? = some (.vector v)) (hk : k < v.width) :
    m (tableBase p raw + (oldPC p i + k)) = 5248000 + offset p i + k :=
  table_fence (h.layout entries).1 src hk

end Input
end FormLang.Stage2.SimdGuest
