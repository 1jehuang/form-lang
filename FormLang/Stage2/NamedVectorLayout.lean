import FormLang.Stage2.NamedVectorPlan

/-!
# Mixed source positions in reserved Sys coordinates

Only the first pass consumes `layout`. It reuses `NamedControl.mark`,
whose input projection is precisely a sequence of widths and optional
label bindings. Each fixed row contributes an anonymous unit of width,
never emitted as code. Actual instructions are produced by `emitFrom` or
`linkFrom`. The setup precedes *all* source labels, including the first.
-/
namespace FormLang.Stage2.NamedVector
open NamedParse (Bytes)
open NamedControl (Cmd)
open Simd.Relocation (Row Plan reserve)

variable {n m : Nat} {ss : List (Stmt n m)}

def Stmt.width : Stmt n m → Nat
  | .control c => c.width
  | .vector a => a.setup.code.length + a.slots

def Stmt.binds : Stmt n m → Option Bytes
  | .control c => c.binds
  | .vector _ => none

def Stmt.uses : Stmt n m → Option Bytes
  | .control c => c.uses
  | .vector _ => none

def labels (ss : List (Stmt n m)) := ss.filterMap Stmt.binds

def references (ss : List (Stmt n m)) := ss.filterMap Stmt.uses

def size : List (Stmt n m) → Nat
  | [] => 0
  | s :: ss => s.width + size ss

theorem size_append (xs ys : List (Stmt n m)) : size (xs ++ ys) = size xs + size ys := by
  induction xs <;> simp [size, *, Nat.add_assoc]

theorem zero_size (ss : List (Stmt n m)) :
    size ss = 0 ↔ ∀ s ∈ ss, ∃ x, s = .control (.label x) := by
  have one (s : Stmt n m) : s.width = 0 ↔ ∃ x, s = .control (.label x) := by
    cases s with
    | control c => simpa [Stmt.width, NamedControl.size] using NamedControl.zero_size [c]
    | vector a => simp [Stmt.width, Action.slots]; split <;> simp
  induction ss <;> simp [size, *]

/-- A single fixed row, with no binding, reference or dependence on
the scalar register count. Even a vector-only file can have labels. -/
private def unitRow : Cmd 1 := .scalar (.assign 0 (.lit 0))

private def units (k : Nat) := List.replicate k unitRow

private theorem units_shape (k : Nat) :
    NamedControl.size (units k) = k ∧ NamedControl.labels (units k) = [] := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    rw [show units (k+1) = unitRow :: units k from List.replicate_succ]
    change 1 + NamedControl.size (units k) = k + 1 ∧ NamedControl.labels (units k) = []
    rw [ih.1, Nat.add_comm]; exact ⟨rfl, ih.2⟩

private def markRows (s : Stmt n m) : List (Cmd 1) :=
  match s.binds with
  | none => units s.width
  | some x => [.label x]

private theorem mark_shape (s : Stmt n m) :
    NamedControl.size (markRows s) = s.width ∧ NamedControl.labels (markRows s) = s.binds.toList := by
  unfold markRows
  cases h : s.binds with
  | none => exact units_shape _
  | some x =>
    cases s with
    | vector => contradiction
    | control c => cases c <;> simp [Stmt.binds, Cmd.binds] at h; exact ⟨rfl, rfl⟩

private theorem shape (ss : List (Stmt n m)) :
    NamedControl.size (ss.flatMap markRows) = size ss ∧
    NamedControl.labels (ss.flatMap markRows) = labels ss := by
  induction ss with
  | nil => exact ⟨rfl, rfl⟩
  | cons s ss ih =>
    rw [List.flatMap_cons, NamedControl.size_append, (mark_shape s).1, ih.1, size]
    rw [NamedControl.labels, List.filterMap_append]
    change _ ∧ NamedControl.labels (markRows s) ++ NamedControl.labels (ss.flatMap markRows) = _
    rw [(mark_shape s).2, ih.2, labels, labels, List.filterMap_cons]
    cases s.binds <;> exact ⟨rfl, rfl⟩

def Program.entry (p : Program) := 10 + p.groups.length

def Program.count (p : Program) := p.entry + size p.body

def Program.layout (p : Program) := units p.entry ++ p.body.flatMap markRows

theorem Program.size_layout (p : Program) : NamedControl.size p.layout = p.count := by
  rw [layout, NamedControl.size_append, (units_shape _).1, (shape _).1]; rfl

theorem Program.labels_layout (p : Program) : NamedControl.labels p.layout = labels p.body := by
  rw [layout, NamedControl.labels, List.filterMap_append]
  change NamedControl.labels (units p.entry) ++ NamedControl.labels (p.body.flatMap markRows) = _
  rw [(units_shape _).2, (shape _).2, List.nil_append]

def Program.target (p : Program) := NamedControl.target p.layout

theorem Program.target_bound (p : Program) (x : Bytes) : p.target x ≤ p.count := by
  rw [← size_layout]; exact NamedControl.target_bound _ _

/-- Every label is at the prefix width plus the initial reservation.
No reduction in size for an intervening load, store or jump is allowed. -/
theorem Program.target_eq (p : Program) (nd : (labels p.body).Nodup)
    {pre post : List (Stmt p.scalars.length p.groups.length)} {x : Bytes}
    (atLabel : p.body = pre ++ .control (.label x) :: post) :
    p.target x = p.entry + size pre := by
  have layout : p.layout = (units p.entry ++ pre.flatMap markRows) ++ .label x :: post.flatMap markRows := by
    rw [Program.layout, atLabel, List.flatMap_append, List.flatMap_cons, List.append_assoc]; rfl
  have distinct : (NamedControl.labels p.layout).Nodup := by rw [p.labels_layout]; exact nd
  rw [target, layout, NamedControl.target_eq _ _ _ (layout ▸ distinct),
    NamedControl.size_append, (units_shape _).1, (shape _).1]

theorem label_mem (x : Bytes) : x ∈ labels ss ↔ Stmt.control (.label x) ∈ ss := by
  rw [labels, List.mem_filterMap]
  constructor
  · rintro ⟨s, mem, h⟩
    cases s with
    | vector => contradiction
    | control c => cases c <;> simp [Stmt.binds, Cmd.binds] at h; exact h ▸ mem
  · intro h; exact ⟨_, h, rfl⟩

def Stmt.emit (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat) :
    Stmt n m → List Row
  | .control c => (c.emit addr k).map Row.scalar
  | .vector a => (a.setup.code.map fun b => Row.scalar (.basic b)) ++ [.vector (a.plan homes groups)]

def emitFrom (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat) :
    List (Stmt n m) → List Row
  | [] => []
  | s :: ss => s.emit homes groups addr k ++ emitFrom homes groups addr (k + s.width) ss

def Program.render (p : Program) (k : Nat) :=
  emitFrom p.declared.scalars.2.1 p.declared.bank.2.1 p.target k

def Program.image (p : Program) : List Row :=
  .vector (.init p.groups.length) :: p.render p.entry p.body

theorem reserve_append (xs ys : List Row) : reserve (xs ++ ys) = reserve xs ++ reserve ys :=
  List.flatMap_append

theorem reserve_scalar (xs : List Isa.Instr) : reserve (xs.map Row.scalar) = xs := by
  unfold reserve
  induction xs <;> simp [Row.old, *]

theorem reserve_basic (bs : List Isa.Basic) :
    reserve (bs.map fun b => Row.scalar (.basic b)) = bs.map Isa.Instr.basic := by
  rw [← reserve_scalar (bs.map Isa.Instr.basic), List.map_map]; rfl

theorem reserve_vector (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat)
    (a : Action n m) :
    reserve ((Stmt.vector a).emit homes groups addr k) = a.setup.code.map Isa.Instr.basic ++
      List.replicate a.slots (.basic .fence) := by
  rw [Stmt.emit, reserve_append, reserve_basic]
  simp [reserve, Row.old, a.width]

theorem Stmt.reserved (s : Stmt n m) (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat) :
    (reserve (s.emit homes groups addr k)).length = s.width := by
  cases s with
  | control c => rw [emit, reserve_scalar, c.length_emit]; rfl
  | vector a => rw [reserve_vector, List.length_append, List.length_map, List.length_replicate]; rfl

theorem reserved_length (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat)
    (ss : List (Stmt n m)) : (reserve (emitFrom homes groups addr k ss)).length = size ss := by
  induction ss generalizing k with
  | nil => rfl
  | cons s ss ih => rw [emitFrom, reserve_append, List.length_append, s.reserved, ih, size]

theorem emitFrom_append (homes : n ≤ 26) (groups : m ≤ 16) (addr : Bytes → Nat) (k : Nat)
    (pre post : List (Stmt n m)) :
    emitFrom homes groups addr k (pre ++ post) = emitFrom homes groups addr k pre ++
      emitFrom homes groups addr (k + size pre) post := by
  induction pre generalizing k <;> simp [emitFrom, size, Nat.add_assoc, *]

theorem Program.reserve_eq (p : Program) : reserve p.image =
    List.replicate p.entry (.basic .fence) ++ reserve (p.render p.entry p.body) := rfl

theorem Program.count_eq (p : Program) : (reserve p.image).length = p.count := by
  rw [p.reserve_eq, List.length_append, List.length_replicate, render, reserved_length]; rfl

end FormLang.Stage2.NamedVector
