import FormLang.Stage2.RegisterGuestVectorAction
import FormLang.Stage2.RegisterGuestPassReserve
import FormLang.Stage2.RegisterGuestLine
import FormLang.Stage2.RegisterGuestExpr

/-!
# Running the slot 8 vector statement producer

`vectorStart` is the cut just after the common statement dispatch. For a
store this still precedes address computation and the source lookahead.
`vector_run_live` instantiates the expression cut with its proved guest
path. The conclusion is a named execution, not a machine-safety claim.
-/
namespace FormLang.Stage2.RegisterGuest
open Isa SelfHost SelfHost.Stage1
open NamedParse (Names)
open NamedControl (MarkedRow)
open NamedVector (Action Stmt Form)

/-- At the last slot the source only checks the address of that slot,
not the incremented `pc`. The stricter next-statement bound is optional.
The saved prefix intervals and high tape are separate from stack scratch. -/
structure VectorFrame (d : Dict) (ns vs : Names) (s t : St) (ts : MarkedRow)
    (a : Action ns.length vs.length) : Prop
    extends Emitted s t ts (Wire.words d (Wire.stmt (.vector a))) a.record where
  pcBound : t.regs R.pc < 75540
  cursorBound : t.regs R.cursor ≤ 1500000
  symbols : Symbols d ns vs t.mem
  labels : ∀ x, d x ≠ 0 → t.mem (d x + 4) = s.mem (d x + 4)
  tape : Tape d t.mem (s.regs R.p) (ts ++ [lf])
  earlierRows : ∀ i, 10000 ≤ i → i < s.regs R.pc → t.mem i = s.mem i
  earlierRecords : ∀ i, 1048576 ≤ i → i < s.regs R.cursor → t.mem i = s.mem i

namespace VectorExec
variable {d : Dict} {ns vs : Names} {s u t : St} {ts : MarkedRow}
  {a : Action ns.length vs.length}

private theorem not_init {n m : Nat} (a : Action n m) : a.record.head? ≠ some 16 := by
  cases a with
  | store => simp [Action.record]
  | assign dst r =>
    cases r with
    | bin f x y => rw [binary_record]; cases f <;> simp [opcode]
    | _ => simp [Action.record]

/-- The scalar setup survives because both writes in `reserve` start at
or above its end. The only opcode that updates `gap` is VINIT. -/
private theorem emitted (d : Dict) (pre : Staged s u ts.length a) (post : Reserved u t)
    (apart : u.regs R.pc ≤ u.regs R.cursor) :
    Emitted s t ts (Wire.words d (Wire.stmt (.vector a))) a.record := by
  have op : u.regs R.op ≠ 16 := by
    have ne := not_init a
    rw [← pre.record] at ne
    exact fun eq => ne (congrArg some eq)
  refine ⟨post.p.trans pre.p,?_,?_,post.count.trans pre.count,?_,?_,?_,?_⟩
  · rw [Wire.length_words, Wire.length_stmt, Stmt.width, post.pc, pre.pc, pre.link]; omega
  · rw [post.cursor,pre.cursor,← pre.record]; rfl
  · rw [post.gap,ite_eq_right op,pre.gap]
  · rw [Wire.words_stmt,At_append,assemble_length,List.length_map,← pre.pc]
    refine ⟨At_frame pre.code ?_,?_⟩
    · intro i _ hi
      rw [assemble_length,List.length_map,← pre.pc] at hi
      exact post.same i (.inl (Nat.lt_of_lt_of_le hi apart)) (.inl hi)
    · rw [← pre.link]; exact post.code
  · rw [← pre.cursor,← pre.record]; exact post.record
  · intro i stack rows records
    have := pre.pc
    have := post.pc
    have := pre.cursor
    have := post.cursor
    exact (post.same i (by omega) (by omega)).trans (pre.same i stack (by omega))

private theorem finish (env : Env d ns vs s) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (pre : Staged s u ts.length a)
    (last : s.regs R.pc + 4*((Stmt.vector a).width-1) < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000) :
    ∃ t, Run B.reserve u B.next_line t ∧ VectorFrame d ns vs s t ts a := by
  rw [Stmt.width] at last
  have pos : 0 < a.slots := by unfold Action.slots; split <;> decide
  have pc := pre.pc
  have link := pre.link
  have cursor := pre.cursor
  have lo := env.p
  have line : u.mem (u.regs R.p) = 10 := by
    rw [pre.p,pre.same _ (.inr (by omega)) (.inr (by omega))]
    exact (Tape.append_iff.mp tape).2.1.code
  obtain ⟨t,run,post⟩ := reserve line (by omega) (by omega) (by omega)
  have rows : t.regs R.pc < 75540 := by rw [post.pc]; omega
  have bound : t.regs R.cursor ≤ 1500000 := by rw [post.cursor,cursor]; exact chi
  have out := emitted d pre post (by omega)
  have high := out.above (by omega) bound
  refine ⟨t,run,out,rows,bound,out.scalar (by omega) bound env.sym,?_,?_,?_,?_⟩
  · intro x hit
    have := env.sym.bounds x hit
    exact high _ (by omega)
  · exact tape.frame fun i h _ => high i (by omega)
  · intro i low hi
    exact out.same i (.inr (by omega)) (.inl hi) (.inl (by omega))
  · intro i low hi
    exact out.same i (.inr (by omega)) (.inr (by omega)) (.inl hi)

/-- The exact budget of the `slot` guard permits the final row at 75532.
The next statement's `next_line` check is outside this path. -/
theorem run_last (operand : ExprOperand) (env : Env d ns vs s) (a : Action ns.length vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (valid : a.ok = true) (last : s.regs R.pc + 4*((Stmt.vector a).width-1) < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000)
    (name : s.regs R.name = s.mem (s.regs R.p)) :
    ∃ t, Run (vectorStart a) s B.next_line t ∧ VectorFrame d ns vs s t ts a := by
  have room : s.regs R.pc + 4*a.setup.code.length < 75536 := by
    have pos : 0 < a.slots := by unfold Action.slots; split <;> decide
    rw [Stmt.width] at last
    omega
  obtain ⟨u,path,pre⟩ := stage operand env a tape form valid room name
  obtain ⟨t,run,out⟩ := finish env tape pre last clo chi
  exact ⟨t,path.trans run,out⟩

end VectorExec

/-- Common statement-budget interface for the body loop. -/
theorem vector_run (operand : ExprOperand) {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}
    (a : Action ns.length vs.length) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (valid : a.ok = true) (p : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (limit : s.regs R.pc + 4*(Stmt.vector a).width < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000)
    (tmp : s.regs R.tmp = ns.length) (name : s.regs R.name = s.mem (s.regs R.p)) :
    ∃ t, Run (vectorStart a) s B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.stmt (.vector a))) a.record := by
  obtain ⟨t,path,out⟩ := VectorExec.run_last operand ⟨sym,p,pc,tmp⟩ a tape form valid
    (by omega) clo chi name
  exact ⟨t,path,out.toEmitted⟩

/-- No unresolved operand execution premise. -/
theorem vector_run_live {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}
    (a : Action ns.length vs.length) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (valid : a.ok = true) (p : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (limit : s.regs R.pc + 4*(Stmt.vector a).width < 75536)
    (clo : 1048576 ≤ s.regs R.cursor) (chi : s.regs R.cursor + 4 ≤ 1500000)
    (tmp : s.regs R.tmp = ns.length) (name : s.regs R.name = s.mem (s.regs R.p)) :
    ∃ t, Run (vectorStart a) s B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.stmt (.vector a))) a.record :=
  vector_run expr_operand a sym tape form valid p pc limit clo chi tmp name

end FormLang.Stage2.RegisterGuest
