import FormLang.Simd.Rvv
import FormLang.Stage2.NativePass
import FormLang.Stage2.SysReloc

/-!
# Reservation layout in `bootstrap/simd.form`

The interface here is the sequence of scalar rows and consumed vector plan
rows, not the named source text. The scalar input to the pass is obtained by
reserving *one fence per vector word*. We use the ordinary scalar backend's
actual instruction lengths, including variable-length literals. The compact
indices number rows, the old indices number scalar records, and the native
offsets count 32-bit instructions. None of these three coordinates coincide
in general.

These are algorithm-level theorems. Typing of the vector plan (including
registers below the declared count and the unique initial setup), scalar
operand checks, input framing and execution of the Form guest are separate.
-/
namespace FormLang.Simd.Relocation
open Backend.Rv64 Stage2

/-- Operands in the plan, in their wire order. A transfer uses a scalar
address register, not a resolved address. -/
inductive Plan where
  | init (groups : Nat)
  | mov (d a : Reg)
  | complement (d a : Reg)
  | splat (d : Reg) (a : Fin 27)
  | load (d : Reg) (a : Fin 27)
  | store (d : Reg) (a : Fin 27)
  | bin (op : Bin) (d a b : Reg)

private def binaryTag : Bin → Nat
  | .add => 22 | .sub => 23 | .mul => 24 | .band => 25
  | .bor => 26 | .bxor => 27 | .shl => 28 | .shr => 29

def Plan.cells : Plan → List Nat
  | .init n => [16, n, 0, 0]
  | .mov d a => [17, d.val, a.val, 0]
  | .complement d a => [18, d.val, a.val, 0]
  | .splat d a => [19, d.val, a.val, 0]
  | .load d a => [20, d.val, a.val, 0]
  | .store d a => [21, d.val, a.val, 0]
  | .bin op d a b => [binaryTag op, d.val, a.val, b.val]

/-- Number of fences consumed by `validate`. -/
def Plan.width : Plan → Nat
  | .init n => 10 + n
  | .load .. | .store .. => 8
  | _ => 1

private def home (a : Fin 27) := 163840 + 32768 * a.val

private def transfer (last : Nat) (d : Reg) (a : Fin 27) : List Nat :=
  [1079395 + home a, 2123875 + home a, 3754951187 + home a, 2258019,
   1048691, 3150355 + home a, 3277363, last + 256 * d.val]

/-- The actual contiguous writes at `patch`, independently of `width`.
The scalar code is never re-encoded here. -/
def Plan.patch : Plan → List Nat
  | .init n =>
    [536871443, 268574835, 3448926807, 4290904595, 132195, 1048691,
     16777399, 4291854483, 4407, 4291887379] ++
      (List.range n).map (fun i => 1577070679 + 256 * i)
  | .mov d a => [1577058391 + 256 * d.val + 65536 * a.val]
  | .complement d a => [772780119 + 256 * d.val + 2097152 * a.val]
  | .splat d a => [1577074775 + 256 * d.val + home a]
  | .load d a => transfer 33714183 d a
  | .store d a => transfer 33714215 d a
  | .bin op d a b => [Rvv.rvword op d a b]

@[simp] theorem Plan.cells_length (v : Plan) : v.cells.length = 4 := by cases v <;> rfl

theorem Plan.width_pos (v : Plan) : 0 < v.width := by
  cases v <;> simp only [width] <;> omega

@[simp] theorem Plan.patch_length (v : Plan) : v.patch.length = v.width := by
  cases v <;> first | rfl | simp only [patch, width, List.length_append,
    List.length_map, List.length_range]
  rfl

/-- The `copy` narrowing check for the words written by `patch`. -/
theorem Plan.patch_bound (v : Plan) (groups : ∀ n, v = .init n → n ≤ 16)
    {w : Nat} (mem : w ∈ v.patch) : w < 2^32 := by
  cases v with
  | init n =>
    rw [patch] at mem
    rcases List.mem_append.mp mem with fixed | clear
    · simp at fixed; omega
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp clear
      have := List.mem_range.mp hi
      have := groups n rfl
      omega
  | bin op d a b =>
    rw [patch, List.mem_singleton] at mem
    rw [mem]; exact (Rvv.rvword_fields op d a b).1
  | mov | complement | splat | load | store => simp [patch, transfer, home] at mem; omega

inductive Row where
  | scalar (ins : Isa.Instr)
  | vector (plan : Plan)

def Row.old : Row → List Isa.Instr
  | .scalar ins => [ins]
  | .vector v => List.replicate v.width (.basic .fence)

def Row.words : Row → Nat
  | .scalar ins => rvLen ins
  | .vector v => v.patch.length

theorem Row.old_pos (r : Row) : 0 < r.old.length := by
  cases r with
  | scalar => exact Nat.zero_lt_one
  | vector v => simpa [old] using v.width_pos

/-- `rvLen` of the reserved *scalar* ISA agrees with the number of
instructions after the writes, even for a multi-word scalar row. -/
theorem Row.old_words (r : Row) : (r.old.map rvLen).sum = r.words := by
  cases r with
  | scalar => simp [old, words]
  | vector v => simp [old, words, List.map_replicate, rvLen_fence]

def reserve (p : List Row) := p.flatMap Row.old

def oldPC (p : List Row) (i : Nat) := (reserve (p.take i)).length

def offset (p : List Row) (i : Nat) := ((p.take i).map Row.words).sum

variable {p : List Row} {i j : Nat} {r : Row}

@[simp] theorem oldPC_zero (p : List Row) : oldPC p 0 = 0 := rfl

@[simp] theorem oldPC_terminal (p : List Row) : oldPC p p.length = (reserve p).length := by
  simp [oldPC]

theorem oldPC_succ (h : p[i]? = some r) : oldPC p (i+1) = oldPC p i + r.old.length := by
  simp [oldPC, List.take_add_one, h, reserve]

theorem offset_succ (h : p[i]? = some r) : offset p (i+1) = offset p i + r.words := by
  simp [offset, List.take_add_one, h]

theorem oldPC_strict (lt : i < j) (endpt : j ≤ p.length) : oldPC p i < oldPC p j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have hj : j < p.length := by omega
    rw [oldPC_succ (List.getElem?_eq_getElem hj)]
    have := p[j].old_pos
    by_cases e : i = j
    · subst i; omega
    have := ih (by omega) (by omega)
    omega

theorem oldPC_le (h : i ≤ p.length) : oldPC p i ≤ (reserve p).length := by
  rcases Nat.eq_or_lt_of_le h with rfl | lt
  · simp
  · simpa using Nat.le_of_lt (oldPC_strict lt (Nat.le_refl p.length))

theorem oldPC_lt (h : i < p.length) : oldPC p i < (reserve p).length := by
  simpa using oldPC_strict h (Nat.le_refl p.length)

theorem reserve_length (p : List Row) : p.length ≤ (reserve p).length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons a p ih =>
    change _ ≤ (a.old ++ reserve p).length
    rw [List.length_append, List.length_cons]
    have := a.old_pos
    omega

theorem reserve_words (p : List Row) : ((reserve p).map rvLen).sum = (p.map Row.words).sum := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    change ((a.old ++ reserve p).map rvLen).sum = _
    rw [List.map_append, List.sum_append, a.old_words, ih]
    rfl

/-- Any position in a flattened row can be read using just its prefix
length. Used for both ISA images and the native patch stream. -/
theorem flat_slot {α β : Type} {p : List β} {r : β} (f : β → List α) (h : p[i]? = some r)
    (hj : j < (f r).length) :
    (p.flatMap f)[((p.take i).flatMap f).length + j]? = (f r)[j]? := by
  obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp h
  have split : p.flatMap f = (p.take i).flatMap f ++ (f r ++ (p.drop (i+1)).flatMap f) := by
    conv => lhs; rw [← List.take_append_drop i p, List.drop_eq_getElem_cons lt, eq]
    rw [List.flatMap_append, List.flatMap_cons]
  rw [split, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left hj]

theorem reserve_slot (h : p[i]? = some r) (hj : j < r.old.length) :
    (reserve p)[oldPC p i + j]? = r.old[j]? := flat_slot Row.old h hj

theorem reserve_scalar {ins : Isa.Instr} (h : p[i]? = some (.scalar ins)) :
    (reserve p)[oldPC p i]? = some ins := reserve_slot h (j := 0) Nat.zero_lt_one

theorem reserve_fence {v : Plan} (h : p[i]? = some (.vector v)) (hj : j < v.width) :
    (reserve p)[oldPC p i + j]? = some (.basic .fence) := by
  rw [reserve_slot h (by simpa [Row.old] using hj), Row.old, List.getElem?_replicate_of_lt hj]

/-- Includes `i = p.length`, the ECALL, not a fifth cell on the final row. -/
theorem start_reserve (p : List Row) (i : Nat) :
    start (reserve p) (oldPC p i) = offset p i := by
  have split : reserve p = reserve (p.take i) ++ reserve (p.drop i) := by
    rw [reserve, reserve, reserve, ← List.flatMap_append, List.take_append_drop]
  unfold start oldPC
  rw [split, List.take_left, reserve_words]
  rfl

theorem start_fence {v : Plan} (h : p[i]? = some (.vector v)) (hj : j ≤ v.width) :
    start (reserve p) (oldPC p i + j) = offset p i + j := by
  induction j with
  | zero => exact start_reserve p i
  | succ j ih =>
    obtain ⟨lt, eq⟩ := List.getElem?_eq_some_iff.mp (reserve_fence h (j := j) hj)
    rw [← Nat.add_assoc, start_succ _ lt, eq, rvLen_fence, ih (by omega), Nat.add_assoc]

/-- The `record` check against the *scalar* compiler's absolute table. -/
theorem table_entry {s : Isa.MSt} (tab : SysReloc.Table (reserve p) NativePass.payload s)
    (hi : i ≤ p.length) :
    s.mem (s.regs 11 + oldPC p i) = 5248000 + offset p i := by
  rw [tab _ (oldPC_le hi), start_reserve]; rfl

/-- At `validate`, the table advances one word on every fence, including
interiors that may not be branch targets. -/
theorem table_fence {s : Isa.MSt} (tab : SysReloc.Table (reserve p) NativePass.payload s)
    {v : Plan} (h : p[i]? = some (.vector v)) (hj : j < v.width) :
    s.mem (s.regs 11 + (oldPC p i + j)) = 5248000 + offset p i + j := by
  obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp (reserve_fence h hj)
  rw [tab _ (Nat.le_of_lt lt), start_fence h (Nat.le_of_lt hj), Nat.add_assoc]; rfl

/-- At `scalar_words`, subtracting the two table entries gives the exact
scalar instruction count, not an ISA-row count. -/
theorem table_scalar {s : Isa.MSt} (tab : SysReloc.Table (reserve p) NativePass.payload s)
    {ins : Isa.Instr} (h : p[i]? = some (.scalar ins)) :
    s.mem (s.regs 11 + (oldPC p i + 1)) - s.mem (s.regs 11 + oldPC p i) = rvLen ins := by
  have hi := (List.getElem?_eq_some_iff.mp h).choose
  have e : oldPC p (i+1) = oldPC p i + 1 := oldPC_succ h
  rw [← e, table_entry tab hi, table_entry tab (Nat.le_of_lt hi), offset_succ h, Row.words]
  omega

/-- Header capacities of the compact image and patched payload (including
ECALL) follow from the scalar image bound, without a separate size oracle. -/
theorem capacities (h : (Isa.assemble (reserve p)).length ≤ 65536) :
    4 * p.length ≤ (Isa.assemble (reserve p)).length ∧ (reserve p).length ≤ 16384 ∧
    offset p p.length + 1 ≤ 241664 := by
  rw [Isa.assemble_length] at h ⊢
  have := reserve_length p
  have bound := SysReloc.capacity (reserve p) (oldPC p p.length)
  rw [start_reserve, oldPC_terminal] at bound
  omega

end FormLang.Simd.Relocation
