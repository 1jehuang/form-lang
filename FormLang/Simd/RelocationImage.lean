import FormLang.Simd.RelocationBranch

/-!
# Relocation at the four-cell ISA interface

Model just the relocation pass on parsed scalar instructions and vector
plan rows. The non-control scalar operand, width and memory checks are
separate. In particular `compact` is not a replacement validator. There is
one result per surviving row. A failed lookup on any edge fails the pass.
-/
namespace FormLang.Simd.Relocation

/-- The three possible control shapes. The Form pass admits only a forward
conditional. It does not interpret a backward conditional as a jump. -/
inductive Edge where
  | cond (reg : Fin 27)
  | jump (back : Bool)

def Edge.back : Edge → Bool
  | .cond _ => false
  | .jump b => b

def Edge.instr (e : Edge) (m : Nat) : Isa.Instr :=
  match e with
  | .cond r => .bz r.val m
  | .jump b => .jmp (signed b m)

def Edge.cells (e : Edge) (m : Nat) : List Nat :=
  match e with
  | .cond r => [6, r.val, 0, m]
  | .jump b => [7, b.toNat, m, 0]

theorem Edge.encode (e : Edge) (m : Nat) (canonical : e.back = true → 0 < m) :
    Isa.encode (e.instr m) = e.cells m := by
  cases e with
  | cond => simp [instr, cells, Isa.encode, Isa.encInt]
  | jump b =>
    cases b
    · simp [instr, cells, signed, Isa.encode, Isa.encInt]
    · have pos := canonical rfl
      simp [instr, cells, signed, Isa.encode, Isa.encInt, show ¬m = 0 by omega]

/-- `emit` followed by the second pass. Encoding an `Isa.Instr` already
fixes the unused jump field to zero and its sign to 0 or 1. Fence rows
have been consumed by their owning vector, never emitted as scalars. -/
def compactRow (p : List Row) (i : Nat) : Row → Option (List Nat)
  | .vector v => some v.cells
  | .scalar (.bz d o) =>
    let (a, b) := Isa.encInt o
    if d > 26 ∨ a ≠ 0 then none
    else (retarget p i false b).map fun q => [6, d, 0, q]
  | .scalar (.jmp o) =>
    let (d, a) := Isa.encInt o
    (retarget p i (d == 1) a).map fun q => [7, d, q, 0]
  | .scalar (.basic .fence) | .scalar (.basic (.ldw ..)) | .scalar (.basic (.stw ..)) => none
  | .scalar ins => some (Isa.encode ins)

def compact (p : List Row) : Option (List (List Nat)) :=
  (p.mapIdx (compactRow p)).mapM id

variable {p : List Row} {i j m k : Nat} {r : Row} {image : List (List Nat)} {e : Edge}

theorem compact_edge (p : List Row) (i : Nat) (canonical : e.back = true → 0 < m) :
    compactRow p i (.scalar (e.instr m)) = (retarget p i e.back m).map (e.cells ·) := by
  cases e with
  | cond d =>
    simp [compactRow, Edge.instr, Edge.cells, Edge.back, Isa.encInt, show ¬ d.val > 26 by omega]
  | jump b =>
    cases b
    · simp [compactRow, Edge.instr, Edge.cells, Edge.back, signed, Isa.encInt]
    · have pos := canonical rfl
      simp [compactRow, Edge.instr, Edge.cells, Edge.back, signed, Isa.encInt, show ¬m = 0 by omega]

/-- No assumption of a successful compact pass. For an in-bounds scalar
image the exact acceptance criterion is a noninitial boundary, including
the terminal. There is no additional compact-distance obligation. -/
theorem compact_edge_iff (size : (reserve p).length ≤ 16384) (hi : i < p.length)
    (canonical : e.back = true → 0 < m) :
    (compactRow p i (.scalar (e.instr m))).isSome = true ↔
      ∃ j, 0 < j ∧ j ≤ p.length ∧ (oldPC p i : Int) + signed e.back m = oldPC p j := by
  rw [compact_edge p i canonical, Option.isSome_map, Option.isSome_iff_exists]
  constructor
  · rintro ⟨q, hit⟩
    obtain ⟨j, pos, le, eq, _⟩ := retarget_sound hit
    exact ⟨j, pos, le, eq⟩
  · rintro ⟨j, pos, le, eq⟩
    cases dir : e.back <;> rw [dir, signed] at eq
    · exact ⟨_, (forward (m := m) size hi pos le (by simp at eq; omega)).1⟩
    · exact ⟨_, (backward size hi pos le (canonical dir) (by simp at eq; omega)).1⟩

private theorem sequence_iff {α : Type} (xs : List (Option α)) (ys : List α) :
    xs.mapM id = some ys ↔ xs = ys.map some := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp
  | cons x xs ih =>
    cases x <;> cases ys <;> simp [bind, Option.bind_eq_some_iff, pure, ih]
    exact and_comm

theorem compact_iff : compact p = some image ↔ p.mapIdx (compactRow p) = image.map some :=
  sequence_iff _ _

theorem compact_at (ok : compact p = some image) (h : p[i]? = some r) :
    ∃ fields, image[i]? = some fields ∧ compactRow p i r = some fields := by
  have same := congrArg (fun xs => xs[i]?) (compact_iff.mp ok)
  simp only [List.getElem?_mapIdx, List.getElem?_map, h, Option.map_some] at same
  cases hi : image[i]? with
  | none => rw [hi] at same; contradiction
  | some fields =>
    rw [hi, Option.map_some] at same
    exact ⟨fields, rfl, Option.some.inj same⟩

theorem compact_reject (h : p[i]? = some r) (fail : compactRow p i r = none) :
    compact p = none := by
  cases ok : compact p with
  | none => rfl
  | some image =>
    obtain ⟨_, _, hit⟩ := compact_at ok h
    rw [fail] at hit; contradiction

private theorem row_length {fields : List Nat} (h : compactRow p i r = some fields) :
    fields.length = 4 := by
  cases r with
  | vector v => cases h; exact v.cells_length
  | scalar ins =>
    cases ins with
    | basic b => cases b <;> cases h <;> rfl
    | bz =>
      simp only [compactRow] at h
      split at h
      · contradiction
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl
    | jmp =>
      simp only [compactRow] at h
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h; rfl

theorem compact_width (ok : compact p = some image) : ∀ fields ∈ image, fields.length = 4 := by
  have len : image.length = p.length := by
    simpa using congrArg List.length (compact_iff.mp ok).symm
  intro fields member
  obtain ⟨i, lt, eq⟩ := List.getElem_of_mem member
  obtain ⟨x, hx, row⟩ := compact_at ok (List.getElem?_eq_getElem (show i < p.length by omega))
  rw [List.getElem?_eq_getElem lt, eq] at hx
  cases hx
  exact row_length row

private theorem image_length (width : ∀ fields ∈ image, fields.length = 4) :
    image.flatten.length = 4 * image.length := by
  induction image with
  | nil => rfl
  | cons x xs ih =>
    rw [List.forall_mem_cons] at width
    rw [List.flatten_cons, List.length_append, width.1, ih width.2, List.length_cons]
    omega

/-- Exact compact cursor `[524285]`, in cells. -/
theorem compact_size (ok : compact p = some image) :
    image.length = p.length ∧ image.flatten.length = 4 * p.length := by
  have len : image.length = p.length := by
    simpa using congrArg List.length (compact_iff.mp ok).symm
  exact ⟨len, by rw [image_length (compact_width ok), len]⟩

/-- `fetchW` still reads a scalar control from the actual loaded compact
cells at `base + 4*i`. Neighbouring vector rows need not decode as scalars. -/
theorem compact_fetch (ok : compact p = some image) {ins : Isa.Instr}
    (hit : image[i]? = some (Isa.encode ins)) (mem : Nat → Nat) (base : Nat) :
    Isa.fetchW (Isa.loadImg mem base image.flatten) base image.length i = some ins := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  have width := compact_width ok
  have size := image_length width
  have head : (image.take i).flatten.length = 4 * i := by
    rw [image_length (fun x hx => width x (List.mem_of_mem_take hx)), List.length_take,
      Nat.min_eq_left (Nat.le_of_lt lt)]
  have read (k : Nat) (hk : k < 4) : Isa.loadImg mem base image.flatten (base + 4*i + k) =
      (Isa.encode ins)[k]! := by
    have slot := flat_slot id hit (j := k) (by simpa [Isa.encode_length] using hk)
    rw [List.flatMap_id, List.flatMap_id, head, id_eq] at slot
    rw [Isa.loadImg, ite_eq_left (by omega), show base + 4*i + k - base = 4*i + k by omega,
      List.getElem!_eq_getElem?_getD, slot, List.getElem!_eq_getElem?_getD]
  simp only [Isa.fetchW, Int.natCast_nonneg, Int.toNat_natCast, lt, and_self, ↓reduceIte]
  have first := read 0 (by decide)
  rw [Nat.add_zero] at first
  rw [first, read 1 (by decide), read 2 (by decide), read 3 (by decide), Isa.decode1_encode]

/-- Soundness at both encoded endpoints. `i` is the compact source, the
scalar source is derived from the row, and `j` is recovered from the map.
The signed result points to `j` even if the edge crosses many reservations. -/
theorem compact_control (ok : compact p = some image)
    (src : p[i]? = some (.scalar (e.instr m))) (canonical : e.back = true → 0 < m) :
    (reserve p)[oldPC p i]? = some (e.instr m) ∧
    ∃ j q, 0 < j ∧ j ≤ p.length ∧ (oldPC p i : Int) + signed e.back m = oldPC p j ∧
      (i : Int) + signed e.back q = j ∧ (e.back = true → 0 < q) ∧
      image[i]? = some (Isa.encode (e.instr q)) := by
  obtain ⟨fields, hit, row⟩ := compact_at ok src
  rw [compact_edge p i canonical] at row
  obtain ⟨q, edge, rfl⟩ := Option.map_eq_some_iff.mp row
  obtain ⟨j, pos, le, old, new, canon⟩ := retarget_sound edge
  refine ⟨reserve_scalar src, j, q, pos, le, old, new, canon, ?_⟩
  rw [e.encode q canon]; exact hit

/-- An interior on any branch fails the entire relocation pass, regardless
of other rows. This includes an interior in the setup reservation. -/
theorem compact_interior (src : p[i]? = some (.scalar (e.instr m)))
    (canonical : e.back = true → 0 < m) {v : Plan} (dst : p[j]? = some (.vector v))
    (pos : 0 < k) (lt : k < v.width)
    (edge : (oldPC p i : Int) + signed e.back m = ↑(oldPC p j + k)) :
    compact p = none := by
  apply compact_reject src
  rw [compact_edge p i canonical, retarget_interior dst pos (by simpa [Row.old] using lt) edge]
  rfl

end FormLang.Simd.Relocation
