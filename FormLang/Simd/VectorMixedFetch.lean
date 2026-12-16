import FormLang.Simd.VectorMixedDecode

/-!
# Recover both PCs from the compact image

`Program.site` derives the actual fetched row and its relation to the
original reserved program. In the control case this includes a single
noninitial destination `j` in the compact, reserved and *decoded* native
coordinates. No relation between the PCs is required of an input path.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch Backend.Rv64 Stage2

structure Program (p : List Row) (rows : List (List Nat)) (raw : List Nat) : Prop where
  typed : VectorPlan.Valid p
  compacted : compact p = some rows
  scalar : ScalarPayload p raw

/-- A classification of the *fetched* compact instruction. The two
magnitudes of a branch are deliberately distinct. `j = p.length` is legal. -/
inductive Site (p : List Row) (code : List Nat) (i : Nat) : Row → Prop where
  | setup {n} : i = 0 → p[i]? = some (.vector (.init n)) → n ≤ 16 → Site p code i (.vector (.init n))
  | vector {n v} : 0 < i → p[i]? = some (.vector v) → v.Valid n → Site p code i (.vector v)
  | basic {b} : 0 < i → p[i]? = some (.scalar (.basic b)) → Site p code i (.scalar (.basic b))
  | control {e : Edge} {m q j} : 0 < i → p[i]? = some (.scalar (e.instr m)) →
      0 < j → j ≤ p.length → (oldPC p i : Int) + signed e.back m = oldPC p j →
      (i : Int) + signed e.back q = j →
      fetch code (offset p i) = some (.rv (e.native ((offset p j : Int) - offset p i))) →
      Site p code i (.scalar (e.instr q))

variable {p : List Row} {rows : List (List Nat)} {raw : List Nat} {i : Nat}

private theorem length_four (h : ∀ row ∈ rows, row.length = 4) :
    rows.flatten.length = 4 * rows.length := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    rw [List.forall_mem_cons] at h
    rw [List.flatten_cons, List.length_append, h.1, ih h.2, List.length_cons]
    omega

private theorem slice (ok : compact p = some rows) {r : List Nat} (src : rows[i]? = some r) :
    (rows.flatten.drop (4*i)).take 4 = r := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp src
  have head : (rows.take i).flatten.length = 4*i := by
    rw [length_four (fun x mem => compact_width ok x (List.mem_of_mem_take mem)),
      List.length_take, Nat.min_eq_left (Nat.le_of_lt lt)]
  have split : rows.flatten = (rows.take i).flatten ++ (r ++ (rows.drop (i+1)).flatten) := by
    conv => lhs; rw [← List.take_append_drop i rows, List.drop_eq_getElem_cons lt, eq]
    rw [List.flatten_append, List.flatten_cons]
  rw [split, List.drop_left' head,
    List.take_left' (compact_width ok _ (List.mem_iff_getElem?.mpr ⟨_, src⟩))]

private theorem fetch_scalar (ok : compact p = some rows) {ins : Isa.Instr}
    (hit : rows[i]? = some (Isa.encode ins)) : fetchRow rows.flatten i = some (.scalar ins) := by
  have lo : (Isa.encode ins)[0]! < 16 := by
    cases ins with
    | basic b => cases b <;> simp [Isa.encode]
    | bz | jmp => simp [Isa.encode]
  have read := Isa.decode1_encode ins
  obtain ⟨op, d, a, b, eq⟩ := Isa.encode_eq ins
  rw [eq] at lo read
  change op < 16 at lo
  change Isa.decode1 op d a b = some ins at read
  rw [fetchRow, slice ok hit, eq, decodeRow, ite_eq_left lo, read, Option.map_some]

private theorem vector_cells (ok : compact p = some rows) {v : Plan}
    (src : p[i]? = some (.vector v)) : rows[i]? = some v.cells := by
  obtain ⟨row, hit, out⟩ := compact_at ok src
  cases out; exact hit

private theorem fetch_vector (ok : compact p = some rows) {v : Plan} {n : Nat}
    (head : p[0]? = some (.vector (.init n))) (bound : n ≤ 16)
    (src : p[i]? = some (.vector v)) (valid : v.Valid n) :
    fetchRow rows.flatten i = some (.vector v) := by
  have fields := vector_cells ok head
  have count : rows.flatten[1]? = some n := by
    cases rows with
    | nil => contradiction
    | cons row rest => cases fields; rfl
  obtain ⟨op, d, a, b, eq, hit⟩ := VectorPlan.decode_cells bound valid
  have lo := (VectorPlan.decode_guards.mp (Option.isSome_iff_exists.mpr ⟨v, hit⟩)).1
  rw [fetchRow, count, Option.getD_some, slice ok (vector_cells ok src), eq, decodeRow,
    ite_eq_right (by omega), ite_eq_right (by omega), hit, Option.map_some]

private theorem edge_site (h : Program p rows raw) (pos : 0 < i) (e : Edge) (m : Nat)
    (src : p[i]? = some (.scalar (e.instr m))) (canonical : e.back = true → 0 < m) :
    ∃ row, fetchRow rows.flatten i = some row ∧ Site p (patched p raw) i row := by
  obtain ⟨j, q, first, last, eq, delta, hit, _, decode⟩ :=
    relocated_control h.scalar h.compacted src canonical
  refine ⟨_, fetch_scalar h.compacted hit, .control pos src first last eq delta ?_⟩
  obtain ⟨w, slot, read⟩ := Option.bind_eq_some_iff.mp decode
  rw [fetch, slot, Option.bind_some]
  exact decode_native (h.scalar.bound h.typed.init_bound w (List.mem_iff_getElem?.mpr ⟨_, slot⟩)) read

private theorem scalar_site (h : Program p rows raw) (pos : 0 < i) {ins : Isa.Instr}
    (src : p[i]? = some (.scalar ins)) :
    ∃ row, fetchRow rows.flatten i = some row ∧ Site p (patched p raw) i row := by
  obtain ⟨_, hit, out⟩ := compact_at h.compacted src
  cases ins with
  | basic b =>
    refine ⟨_, fetch_scalar h.compacted ?_, .basic pos src⟩
    cases b <;> cases out <;> exact hit
  | bz r off =>
    simp only [compactRow] at out
    split at out
    · contradiction
    rename_i guard
    have reg : r < 27 := by omega
    have nonneg : 0 ≤ off := by unfold Isa.encInt at guard; split at guard <;> simp_all
    rw [← Int.toNat_of_nonneg nonneg] at src
    exact edge_site h pos (.cond ⟨r, reg⟩) off.toNat src (by simp [Edge.back])
  | jmp off =>
    by_cases forward : 0 ≤ off
    · rw [← Int.toNat_of_nonneg forward] at src
      exact edge_site h pos (.jump false) off.toNat src (by simp [Edge.back])
    · rw [show off = -(((-off).toNat : Nat) : Int) by omega] at src
      exact edge_site h pos (.jump true) (-off).toNat src (by omega)

theorem Program.site (h : Program p rows raw) (lt : i < p.length) :
    ∃ row, fetchRow rows.flatten i = some row ∧ Site p (patched p raw) i row := by
  obtain ⟨n, tail, layout, pos, bound, _, body⟩ := id h.typed
  have head : p[0]? = some (.vector (.init n)) := by rw [layout]; rfl
  cases i with
  | zero =>
    refine ⟨_, ?_, .setup rfl head bound⟩
    rw [fetchRow, slice h.compacted (vector_cells h.compacted head)]
    simp [Plan.cells, decodeRow, pos, bound]
  | succ k =>
    have src := List.getElem?_eq_getElem lt
    cases eq : p[k+1] with
    | scalar ins => exact scalar_site h (by omega) (src.trans (congrArg some eq))
    | vector v =>
      rw [eq] at src
      have valid : v.Valid n := by
        rw [layout, List.getElem?_cons_succ] at src
        exact body _ (List.mem_iff_getElem?.mpr ⟨k, src⟩)
      exact ⟨_, fetch_vector h.compacted head bound src valid, .vector (by omega) src valid⟩

theorem fetch_end (ok : compact p = some rows) (endpc : p.length ≤ i) :
    fetchRow rows.flatten i = none := by
  rw [fetchRow, List.drop_of_length_le (by rw [(compact_size ok).2]; omega)]
  rfl

end FormLang.Simd.VectorMixed
