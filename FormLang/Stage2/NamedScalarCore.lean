import FormLang.Sys.Encode

/-!
# Named scalar expressions after parsing and name resolution

Model the scalar `expression`, `combine`, `write_value`, `result` and `store`
paths of `bootstrap/registers.form`. A name is its declaration-order index.
Neither the lexer/trie, jumps and labels, vectors, text/buffer limits nor the
execution of the register assembler itself are part of this model. Literal
words are bounded. Values and memory have `Isa` semantics, in particular Nat
addition and saturating subtraction, not unchecked RV64 addition.
-/
namespace FormLang.Stage2.NamedScalar
open Isa

inductive Op where
  | add | sub

/-- Only a left operand or the contents of brackets can be a compound
expression. Thus `x - y + z` is `(x - y) + z`, never `x - (y + z)`. -/
inductive Expr (n : Nat) : Bool → Type where
  | reg {b} (r : Fin n) : Expr n b
  | lit {b} (k : Fin (2^64)) : Expr n b
  | load {b} (addr : Expr n true) : Expr n b
  | bin (lhs : Expr n true) (op : Op) (rhs : Expr n false) : Expr n true

inductive Line (n : Nat) where
  | assign (dst : Fin n) (rhs : Expr n true)
  | store (addr rhs : Expr n true)

/-- There is no scratch bank in the source semantics. -/
@[ext] structure State (n : Nat) where
  regs : Fin n → Nat
  mem : Nat → Nat

variable {n : Nat} {b : Bool}

def view (n : Nat) (s : MSt) : State n := ⟨fun r => s.regs r.val, s.mem⟩

def Op.eval : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub

def Expr.eval {b : Bool} (s : State n) : Expr n b → Nat
  | .reg r => s.regs r
  | .lit k => k.val
  | .load a => s.mem (a.eval s)
  | .bin x op y => op.eval (x.eval s) (y.eval s)

/-- Both sides of a store and all reads of the destination in an assignment
use the old state. Word addresses are evaluated just like values. -/
def Line.eval (s : State n) : Line n → State n
  | .assign d e => {s with regs := fun r => if r = d then e.eval s else s.regs r}
  | .store a e => {s with mem := fun i => if i = a.eval s then e.eval s else s.mem i}

def eval (p : List (Line n)) (s : State n) : State n := p.foldl Line.eval s

/-! ## Record emission

`ok` accumulates the assembler's local rejection tests. A failed block is
never published. The register `src` holds the result, `next` is the new
`tmp`. The stack pointer is measured in three-word frames above 5200.
-/

structure Block where
  code : List Basic
  ok : Bool

structure Result extends Block where
  src : Nat
  next : Nat

def Op.instr : Op → Nat → Nat → Nat → Basic
  | .add => .add
  | .sub => .sub

/-- `base` is the expression's fixed slot (`dst` at `begin_expr`). Only
its last write may be redirected to `dest` instead. Even a redirected
write checks the availability of the original slot. -/
def Expr.expand {b : Bool} (e : Expr n b) (base dest sp : Nat) : Result :=
  match e with
  | .reg r => ⟨⟨[], true⟩, r.val, base⟩
  | .lit k => ⟨⟨[.li dest k.val], base < 27⟩, dest, base + 1⟩
  | .load a =>
    let x := a.expand base base (sp + 1)
    ⟨⟨x.code ++ [.ld dest x.src], sp < 16 && x.ok && base < 27⟩, dest, base + 1⟩
  | .bin lhs op rhs =>
    let x := lhs.expand base base sp
    let y := rhs.expand x.next x.next sp
    ⟨⟨x.code ++ y.code ++ [op.instr dest x.src y.src], x.ok && y.ok && base < 27⟩,
      dest, base + 1⟩

/-- Each line restarts at `n`. A bare copy has no last write to redirect,
so it materializes zero and adds it, including for a self-copy. The address
of a store, in contrast, remains live while its RHS is compiled. -/
def Line.expand : Line n → Block
  | .assign d e =>
    let x := e.expand n d.val 0
    if x.next = n then ⟨[.li n 0, .add d.val x.src n], n < 27⟩ else x.toBlock
  | .store a e =>
    let x := a.expand n n 0
    let y := e.expand x.next x.next 0
    ⟨x.code ++ y.code ++ [.st x.src y.src], x.ok && y.ok⟩

/-- Scalar-only header, nonempty body, depth and scratch admission. The
caller is responsible for the independent source and output buffer limits. -/
def lower (p : List (Line n)) : Option (List Instr) :=
  if 0 < n ∧ n ≤ 26 ∧ !p.isEmpty ∧ p.all (·.expand.ok) then
    some ((p.flatMap (·.expand.code)).map Instr.basic)
  else none

/-! ## Independent resource bounds -/

/-- How many temporary slots stay live after reducing this operand? -/
def Expr.held : Expr n b → Nat
  | .reg _ => 0
  | _ => 1

/-- Peak temporary slots tested, not the number of distinct writes. For
example even a single literal directly assigned to a name tests one slot. -/
def Expr.need {b : Bool} : Expr n b → Nat
  | .reg _ => 0
  | .lit _ => 1
  | .load a => max 1 a.need
  | .bin x _ y => max 1 (max x.need (x.held + y.need))

def Expr.depth {b : Bool} : Expr n b → Nat
  | .reg _ | .lit _ => 0
  | .load a => a.depth + 1
  | .bin x _ y => max x.depth y.depth

def Line.need : Line n → Nat
  | .assign _ e => max 1 e.need
  | .store a e => max a.need (a.held + e.need)

def Line.depth : Line n → Nat
  | .assign _ e => e.depth
  | .store a e => max a.depth e.depth

theorem Expr.held_le (e : Expr n b) : e.held ≤ e.need := by
  cases e with
  | reg | lit => exact Nat.le_refl _
  | load | bin => exact Nat.le_max_left _ _

theorem Expr.next_eq (e : Expr n b) (base dest sp : Nat) :
    (e.expand base dest sp).next = base + e.held := by
  cases e <;> rfl

theorem Expr.src_lt (e : Expr n b) (base sp : Nat) (start : n ≤ base) :
    (e.expand base base sp).src < (e.expand base base sp).next := by
  cases e with
  | reg r => exact Nat.lt_of_lt_of_le r.isLt start
  | _ => exact Nat.lt_succ_self _

theorem Expr.bare (e : Expr n b) (h : e.held = 0) : ∃ r, e = .reg r := by
  cases e <;> first | contradiction | exact ⟨_, rfl⟩

theorem Expr.src_dest (e : Expr n b) (computed : e.held ≠ 0) (base dest sp : Nat) :
    (e.expand base dest sp).src = dest := by
  cases e <;> first | rfl | contradiction

theorem Line.assign_computed (d : Fin n) (e : Expr n true) (computed : e.held ≠ 0) :
    (Line.assign d e).expand = (e.expand n d.val 0).toBlock := by
  simp [Line.expand, Expr.next_eq, computed]

theorem Line.copy (d r : Fin n) :
    (Line.assign d (.reg r)).expand.code = [.li n 0, .add d.val r.val n] := by
  simp [Line.expand, Expr.expand]

/-- At the four-word wire level a non-name assignment changes only the
second field of the last record. The prefix and both operands are fixed. -/
theorem destination_patch (e : Expr n true) (computed : e.held ≠ 0) :
    ∃ (pre : List Basic) (op a b : Nat), ∀ d : Fin n,
      assemble ((Line.assign d e).expand.code.map Instr.basic) =
        assemble (pre.map Instr.basic) ++ [op, d.val, a, b] ∧
      assemble ((e.expand n n 0).code.map Instr.basic) =
        assemble (pre.map Instr.basic) ++ [op, n, a, b] := by
  simp only [Line.assign_computed _ _ computed]
  cases e with
  | reg => contradiction
  | lit k => exact ⟨[], 0, k.val, 0, fun _ => ⟨rfl, rfl⟩⟩
  | load addr =>
    let x := addr.expand n n 1
    refine ⟨x.code, 3, x.src, 0, fun d => ?_⟩
    simp [Expr.expand, x, assemble, encode]
  | bin lhs op rhs =>
    let x := lhs.expand n n 0
    let y := rhs.expand x.next x.next 0
    refine ⟨x.code ++ y.code, (match op with | .add => 1 | .sub => 2), x.src, y.src, fun d => ?_⟩
    cases op <;> simp [Expr.expand, x, y, Op.instr, assemble, encode]

theorem copy_rows (d r : Fin n) :
    assemble ((Line.assign d (.reg r)).expand.code.map Instr.basic) =
      [0, n, 0, 0, 1, d.val, r.val, n] := by
  rw [Line.copy]; rfl

/-- The local tests exactly implement the peak bound. A bare name still
works at `base = 27` (and at maximum nesting). -/
theorem Expr.ok_iff (e : Expr n b) (base dest sp : Nat) (space : base ≤ 27) (stack : sp ≤ 16) :
    (e.expand base dest sp).ok = true ↔ base + e.need ≤ 27 ∧ sp + e.depth ≤ 16 := by
  induction e generalizing base dest sp with
  | reg | lit => simp [expand, need, depth, space, stack, Nat.lt_iff_add_one_le]
  | load a ih =>
    simp only [expand, need, depth, Bool.and_eq_true, decide_eq_true_eq]
    by_cases openFrame : sp < 16
    · rw [ih base base (sp+1) space openFrame]; omega
    · omega
  | bin x op y ihx ihy =>
    simp only [expand, need, depth, Bool.and_eq_true, decide_eq_true_eq, next_eq,
      ihx base base sp space stack]
    by_cases left : base + x.need ≤ 27
    · rw [ihy _ _ sp (Nat.le_trans (Nat.add_le_add_left x.held_le _) left) stack]; omega
    · omega

theorem Line.ok_iff (l : Line n) (homes : n ≤ 26) :
    l.expand.ok = true ↔ n + l.need ≤ 27 ∧ l.depth ≤ 16 := by
  have space : n ≤ 27 := by omega
  cases l with
  | assign d e =>
    simp only [expand, need, depth, Expr.next_eq]
    split
    · obtain ⟨r, rfl⟩ := e.bare (by omega)
      simp [Expr.need, Expr.depth, Nat.lt_iff_add_one_le]
    · rw [e.ok_iff _ _ _ space (by decide)]; omega
  | store a e =>
    simp only [expand, need, depth, Expr.next_eq, Bool.and_eq_true, a.ok_iff n n 0 space (by decide)]
    by_cases left : n + a.need ≤ 27
    · rw [e.ok_iff _ _ _ (Nat.le_trans (Nat.add_le_add_left a.held_le _) left) (by decide)]; omega
    · omega

theorem lower_iff {p : List (Line n)} {code : List Instr} :
    lower p = some code ↔ 0 < n ∧ n ≤ 26 ∧ p ≠ [] ∧
      (∀ l ∈ p, n + l.need ≤ 27 ∧ l.depth ≤ 16) ∧
      code = (p.flatMap (·.expand.code)).map Instr.basic := by
  by_cases homes : n ≤ 26
  · simp [lower, homes, List.all_eq_true, Line.ok_iff _ homes, and_assoc, eq_comm (b := code)]
  · simp [lower, homes]

/-- There is no spill or fallback path, even for a redirected destination. -/
theorem no_scratch {p : List (Line n)} {l : Line n} (inBody : l ∈ p)
    (overflow : 27 < n + l.need) : lower p = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro code ok
  exact Nat.not_lt_of_ge ((lower_iff.mp ok).2.2.2.1 l inBody).1 overflow

end FormLang.Stage2.NamedScalar
