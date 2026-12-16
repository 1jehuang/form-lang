import FormLang.Stage2.NamedVectorLower
import FormLang.Simd.VectorPlanGroup

/-!
# Plan order, fence ownership and scalar operand bounds

The prefix is a flat sequence of four-word records in source order,
independent of labels and scalar code lengths. No ordinary instruction can
be mistaken for a reservation. The scalar suffix is accepted by the same
operand checks used by `simd.form`, even for unreachable code.
-/
namespace FormLang.Stage2.NamedVector
open Isa NamedScalar
open NamedControl (Cmd Bounds Certified)
open Simd.Relocation (Row Plan reserve)
open Simd.Relocation.VectorPlan (plans cells operands)

variable {n m : Nat} {p : Program} {image : List Row}

def Stmt.record : Stmt n m → List Nat
  | .control _ => []
  | .vector a => a.record

def Program.records (p : Program) : List Nat :=
  [16, p.groups.length, 0, 0] ++ p.body.flatMap Stmt.record

private theorem plans_append (xs ys : List Row) : plans (xs ++ ys) = plans xs ++ plans ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [plans, ih]

private theorem plans_scalar (code : List Instr) : plans (code.map Row.scalar) = [] := by
  induction code <;> simp [plans, *]

private theorem record (s : Stmt n m) (homes : n ≤ 26) (groups : m ≤ 16) (addr : NamedParse.Bytes → Nat)
    (k : Nat) : cells (s.emit homes groups addr k) = s.record := by
  cases s with
  | control c => rw [cells, Stmt.emit, plans_scalar]; rfl
  | vector a =>
    have scalar : plans (a.setup.code.map fun b => Row.scalar (.basic b)) = [] := by
      simpa only [List.map_map, Function.comp_def] using plans_scalar (a.setup.code.map Instr.basic)
    rw [cells, Stmt.emit, plans_append, scalar, List.nil_append]
    simp [plans, Stmt.record, a.cells]

theorem Program.cells_eq (p : Program) : cells p.image = p.records := by
  have body (k : Nat) (ss : List (Stmt p.scalars.length p.groups.length)) :
      cells (p.render k ss) = ss.flatMap Stmt.record := by
    unfold render
    induction ss generalizing k with
    | nil => rfl
    | cons s ss ih =>
      rw [emitFrom, cells, plans_append, List.flatMap_append, List.flatMap_cons]
      exact congr (congrArg List.append (record _ _ _ _ _)) (ih _)
  rw [image, records, ← body p.entry p.body, cells, plans, List.flatMap_cons]; rfl

private theorem expr_clean {b} (e : Expr n b) (base dest sp : Nat) :
    Basic.fence ∉ (e.expand base dest sp).code := by
  induction e generalizing base dest sp with
  | reg | lit => simp [Expr.expand]
  | load a ih => simp [Expr.expand, ih]
  | bin x op y left right => cases op <;> simp [Expr.expand, Op.instr, left, right]

private theorem line_clean (l : Line n) : Basic.fence ∉ l.expand.code := by
  cases l with
  | assign d e => rw [Line.expand]; split <;> simp [expr_clean]
  | store => simp [Line.expand, expr_clean]

private theorem control_clean (c : Cmd n) (addr : NamedParse.Bytes → Nat) (k : Nat) :
    Instr.basic .fence ∉ c.emit addr k := by
  have arithmetic (t : NamedControl.Test n) : Basic.fence ∉ t.arith := by
    unfold NamedControl.Test.arith NamedControl.Cmp.calc
    split <;> split <;> simp
  have gate (inv : Bool) (r : Nat) : Instr.basic .fence ∉ NamedControl.gate inv r := by
    cases inv <;> simp [NamedControl.gate]
  cases c with
  | branch t x =>
    simp [Cmd.emit, Cmd.uses, Cmd.fixed, NamedControl.Test.fixed, NamedControl.Test.operands,
      NamedControl.Test.left, NamedControl.Test.right, expr_clean, gate, arithmetic, NamedControl.edge]
  | _ => simp [Cmd.emit, Cmd.uses, Cmd.fixed, NamedControl.edge, line_clean]

private theorem stmt_valid (s : Stmt n m) (homes : n ≤ 26) (groups : m ≤ 16)
    (addr : NamedParse.Bytes → Nat) (k : Nat) : ∀ r ∈ s.emit homes groups addr k, r.Valid m := by
  cases s with
  | control c =>
    intro r mem
    obtain ⟨i, hit, rfl⟩ := List.mem_map.mp mem
    exact fun eq => control_clean c addr k (eq ▸ hit)
  | vector a =>
    rw [Stmt.emit, List.forall_mem_append, List.forall_mem_singleton]
    refine ⟨?_, a.valid homes groups⟩
    intro r mem
    obtain ⟨b, hit, rfl⟩ := List.mem_map.mp mem
    have clean : Basic.fence ∉ a.setup.code := by
      unfold Action.setup
      cases a.arg <;> simp [expr_clean]
    exact fun eq => clean (Instr.basic.inj eq ▸ hit)

/-- Setup is unique. Empty vector *use* is allowed when a scalar body
follows the declaration. A label-only body has already been rejected. -/
theorem Checked.valid (ok : Checked p) : Simd.Relocation.VectorPlan.Valid p.image := by
  have nonempty : p.render p.entry p.body ≠ [] := by
    intro eq
    have len := reserved_length p.declared.scalars.2.1 p.declared.bank.2.1 p.target p.entry p.body
    rw [← Program.render, eq] at len
    exact ok.body ((zero_size _).mp len.symm)
  refine ⟨_, _, rfl, List.length_pos_iff.mpr p.declared.nonempty, p.declared.bank.2.1, nonempty, ?_⟩
  suffices body : ∀ (ss : List (Stmt p.scalars.length p.groups.length)) k,
      ∀ r ∈ p.render k ss, r.Valid p.groups.length from body p.body _
  intro ss k
  unfold Program.render
  induction ss generalizing k with
  | nil => simp [emitFrom]
  | cons s ss ih =>
    rw [emitFrom, List.forall_mem_append]
    exact ⟨stmt_valid s _ _ _ _, ih _⟩

private theorem fences (last k slots : Nat) : Bounds last k (List.replicate slots (.basic .fence)) := by
  induction slots generalizing k with
  | zero => trivial
  | succ slots ih => rw [List.replicate_succ, Bounds]; exact ⟨trivial, ih _⟩

private theorem reserved_bounds (homes : n ≤ 26) (groups : m ≤ 16) (addr : NamedParse.Bytes → Nat)
    (last k : Nat) (within : ∀ x, addr x ≤ last) (ss : List (Stmt n m))
    (safe : ∀ s ∈ ss, s.Safe) (room : k + size ss ≤ last) :
    Bounds last k (reserve (emitFrom homes groups addr k ss)) := by
  induction ss generalizing k with
  | nil => trivial
  | cons s ss ih =>
    rw [size] at room
    rw [List.forall_mem_cons] at safe
    rw [emitFrom, reserve_append]
    apply Bounds.append
    · cases s with
      | control c =>
        rw [Stmt.emit, reserve_scalar]
        exact NamedControl.emit_bounds homes c safe.1 addr within (by rw [Stmt.width] at room; omega)
      | vector a =>
        rw [reserve_vector]
        exact (NamedControl.basic_bounds _ (Action.Safe.basic safe.1)).append (fences ..)
    · rw [s.reserved]; exact ih _ safe.2 (by omega)

theorem certified (ok : lower p = some image) : Certified (reserve image) := by
  obtain ⟨checked, small, rfl⟩ := lower_iff.mp ok
  rw [Certified, p.count_eq, p.reserve_eq]
  refine ⟨small, (fences ..).append ?_⟩
  rw [List.length_replicate, Nat.zero_add]
  exact reserved_bounds _ _ _ _ _ p.target_bound _ checked.limits (Nat.le_refl _)

theorem scalar_operands {code : List Instr} (ok : Certified code) : ∀ i ∈ code, operands i = true := by
  intro i mem
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp mem
  have row := ok.row_ok k hk
  cases h : code[k] with
  | basic b =>
    rw [h] at row
    exact (Simd.Relocation.VectorPlan.operands_basic b).mpr row
  | bz r d =>
    rw [h, NamedControl.RowOK] at row
    exact (Simd.Relocation.VectorPlan.operands_bz r d).mpr ⟨row.1, by omega, by omega⟩
  | jmp d =>
    rw [h, NamedControl.RowOK] at row
    have := ok.1
    exact (Simd.Relocation.VectorPlan.operands_jmp d).mpr (by omega)

/-- Invert both raw streams using the consumer's checks. No admission,
canonical encoding or separation of adjacent fence runs is assumed. -/
theorem admit (ok : lower p = some image) :
    Simd.Relocation.VectorPlan.admit p.records (assemble (reserve image)) = some image := by
  have cert := certified ok
  obtain ⟨checked, small, rfl⟩ := lower_iff.mp ok
  exact Simd.Relocation.VectorPlan.admit_iff.mpr
    ⟨checked.valid, scalar_operands cert, p.cells_eq.symm, rfl, by rw [assemble_length, p.count_eq]; omega⟩

end FormLang.Stage2.NamedVector
