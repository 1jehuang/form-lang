import FormLang.Stage2.RegisterGuestPassSymbols
import FormLang.Stage2.NamedControlParse
import FormLang.Stage2.NamedVectorImage

/-!
# First-pass RAM at `finish` in `bootstrap/registers.form`

`ref` is not an encoded jump. Its second cell is a physical trie address,
not a sign, and its two remaining operands are still zero. In contrast a
fixed row includes the conditional's skip jump and all fence reservations.
No index table, decimal powers, patched words or output text are assumed.
-/
namespace FormLang.Stage2.RegisterGuest.Wire
open Isa SelfHost
open NamedControl (Cmd ptr fields)
open NamedParse (Bytes)
open NamedVector (Stmt)

inductive Row where
  | fixed (i : Instr)
  | ref (x : Bytes)

def Row.cells (d : Dict) : Row → List Nat
  | .fixed i => encode i
  | .ref x => [7,d x,0,0]

def words (d : Dict) (rs : List Row) := rs.flatMap (Row.cells d)

def fences (k : Nat) := List.replicate k (Row.fixed (.basic .fence))

variable {n m : Nat}

def cmd (c : Cmd n) : List Row := c.fixed.map .fixed ++ c.uses.toList.map .ref

def stmt : Stmt n m → List Row
  | .control c => cmd c
  | .vector a => (a.setup.code.map fun b => .fixed (.basic b)) ++ fences a.slots

def scalar (p : NamedControl.Program) := p.body.flatMap cmd

def vector (p : NamedVector.Program) := fences p.entry ++ p.body.flatMap stmt

/-- The only heap fields read during emission. A zero field here means
an unresolved reference, distinct from a reference to row zero. -/
def Labels (d : Dict) (tab : NamedControl.Table) (rs : List Row) (mem : Nat → Nat) : Prop :=
  ∀ x, .ref x ∈ rs → 2000000 ≤ d x ∧ mem (d x + 4) = tab x

structure Ready (d : Dict) (tab : NamedControl.Table) (rs : List Row) (entry : Nat)
    (ws : List Nat) (s : St) : Prop where
  pc : s.regs R.pc = ptr rs.length
  gap : s.regs R.gap = ptr entry
  cursor : s.regs R.cursor = 1048576 + ws.length
  split : s.mem 524285 = 0
  total : s.mem 524287 = 0
  rows : At s.mem 10000 (words d rs)
  records : At s.mem 1048576 ws
  labels : Labels d tab rs s.mem

def ScalarReady (d : Dict) (p : NamedControl.Program) (s : St) :=
  Ready d (fields p.body) (scalar p) 0 [] s

def VectorReady (d : Dict) (p : NamedVector.Program) (s : St) :=
  Ready d (fields p.layout) (vector p) p.entry p.records s

theorem Row.length_cells (d : Dict) (r : Row) : (r.cells d).length = 4 := by
  cases r with
  | fixed i => obtain ⟨_,_,_,_,h⟩ := encode_eq i; rw [cells,h]; rfl
  | ref => rfl

theorem words_append (d : Dict) (rs ts : List Row) :
    words d (rs ++ ts) = words d rs ++ words d ts := List.flatMap_append

theorem length_words (d : Dict) (rs : List Row) : (words d rs).length = 4 * rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    change (r.cells d ++ words d rs).length = _
    rw [List.length_append,Row.length_cells,ih,List.length_cons]; omega

theorem words_fixed (d : Dict) (is : List Instr) : words d (is.map .fixed) = assemble is := by
  rw [words,List.flatMap_map]; rfl

theorem words_fences (d : Dict) (k : Nat) :
    words d (fences k) = Pass.fences k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [fences,List.replicate_succ,Pass.fences_succ,← ih]; rfl

theorem words_cmd (d : Dict) (c : Cmd n) : words d (cmd c) = assemble c.fixed ++
    (match c.uses with | none => [] | some x => [7,d x,0,0]) := by
  rw [cmd,words_append,words_fixed]; cases c.uses <;> rfl

theorem words_stmt (d : Dict) (a : NamedVector.Action n m) :
    words d (stmt (.vector a)) = assemble (a.setup.code.map Instr.basic) ++
      Pass.fences a.slots := by
  rw [stmt,words_append,words_fences,← words_fixed d,List.map_map]; rfl

theorem length_fences (k : Nat) : (fences k).length = k := List.length_replicate

theorem length_cmd (c : Cmd n) : (cmd c).length = c.width := by
  unfold cmd Cmd.width; cases c.uses <;> simp

theorem length_stmt (s : Stmt n m) : (stmt s).length = s.width := by
  cases s with
  | control c => exact length_cmd c
  | vector => rw [stmt,List.length_append,List.length_map,length_fences]; rfl

theorem length_cmds (cs : List (Cmd n)) : (cs.flatMap cmd).length = NamedControl.size cs := by
  induction cs <;> simp only [List.flatMap_nil,List.flatMap_cons,List.length_nil,
    List.length_append,NamedControl.size,length_cmd, *]

theorem length_stmts (ss : List (Stmt n m)) : (ss.flatMap stmt).length = NamedVector.size ss := by
  induction ss <;> simp only [List.flatMap_nil,List.flatMap_cons,List.length_nil,
    List.length_append,NamedVector.size,length_stmt, *]

theorem length_scalar (p : NamedControl.Program) : (scalar p).length = NamedControl.size p.body :=
  length_cmds _

theorem length_vector (p : NamedVector.Program) : (vector p).length = p.count := by
  rw [vector,List.length_append,length_fences,length_stmts]; rfl

theorem ref_cmd (x : Bytes) (c : Cmd n) : Row.ref x ∈ cmd c ↔ c.uses = some x := by
  simp [cmd]

theorem ref_stmt (x : Bytes) (s : Stmt n m) : Row.ref x ∈ stmt s ↔ s.uses = some x := by
  cases s with
  | control c => exact ref_cmd x c
  | vector => simp [stmt,fences,Stmt.uses]

theorem ref_cmds (x : Bytes) (cs : List (Cmd n)) :
    Row.ref x ∈ cs.flatMap cmd ↔ x ∈ NamedControl.references cs := by
  simp only [List.mem_flatMap,ref_cmd,NamedControl.references,List.mem_filterMap]

theorem ref_stmts (x : Bytes) (ss : List (Stmt n m)) :
    Row.ref x ∈ ss.flatMap stmt ↔ x ∈ NamedVector.references ss := by
  simp only [List.mem_flatMap,ref_stmt,NamedVector.references,List.mem_filterMap]

theorem ref_scalar (x : Bytes) (p : NamedControl.Program) :
    Row.ref x ∈ scalar p ↔ x ∈ NamedControl.references p.body := ref_cmds _ _

theorem ref_vector (x : Bytes) (p : NamedVector.Program) :
    Row.ref x ∈ vector p ↔ x ∈ NamedVector.references p.body := by
  rw [vector,List.mem_append,ref_stmts]; simp [fences]

end FormLang.Stage2.RegisterGuest.Wire
