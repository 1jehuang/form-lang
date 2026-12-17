import FormLang.Stage2.RegisterGuestVectorTransfer

/-!
# Address expression calls for vector transfers

The opening bracket is consumed before invoking `expression`, so neither
that bracket nor the closing one generates a scalar load. We transport
both the operand and its lookahead across the setup's actual writes.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open NamedParse (Names Row expression)
open NamedControl (MarkedRow erase)
open NamedScalar (Expr)
open NamedVector (Action checkAddress)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}

private structure Address (d : Dict) (ns vs : Names) (s t : St)
    (e : Expr ns.length true) (k : Nat) (ys : Row) : Prop
    extends Writes s t (e.expand ns.length ns.length 0).code where
  p : t.regs R.p + 3*(ys.length+1) = s.regs R.p + 3*k
  target : t.regs R.target = s.regs R.target
  left : t.regs R.left = (e.expand ns.length ns.length 0).src
  sym : Symbols d ns vs t.mem
  check : Guard t
  close : t.mem (t.regs R.p) = 93
  tail : ∃ us, erase us = ys ∧ Tape d t.mem (t.regs R.p + 3) us

private theorem address (operand : ExprOperand) (env : Env d ns vs s) (e : Expr ns.length true)
    (m : Nat) (mode : s.regs R.mode = m) (range : 1 ≤ m ∧ m ≤ 6) (ys : Row)
    (tape : Tape d s.mem (s.regs R.p) ts) (spell : erase ts = expression ns e ++ .sym 93 :: ys)
    (valid : ((e.expand ns.length ns.length 0).ok && checkAddress e) = true)
    (room : s.regs R.pc + 4*(e.expand ns.length ns.length 0).code.length < 75536) :
    ∃ t, Run B.expression s (exprExit m) t ∧ Address d ns vs s t e ts.length ys := by
  rw [Bool.and_eq_true] at valid
  obtain ⟨xs,_,rfl,text,rest⟩ := List.map_eq_append_iff.mp spell
  obtain ⟨g,us,rfl,suffix⟩ := uncons rest
  obtain ⟨input,stop⟩ := Tape.append_iff.mp tape
  have endTok : s.mem (s.regs R.p + 3*xs.length) = 93 := stop.1.code
  obtain ⟨t,run,out,left,_⟩ := operand e ns.length m env.sym input text env.p env.pc room
    env.tmp mode range ⟨by omega,by omega⟩ valid.1
  have top : t.regs R.pc < 75536 := by rw [out.pc]; exact room
  have high (i : Nat) (lo : 1500000 ≤ i) : t.mem i = s.mem i :=
    out.same i (.inr (by omega)) (.inr (by omega))
  have p := env.p
  have sym := env.sym.frame (n := t.mem) (fun i lo _ => high i (by omega))
  refine ⟨t,run,⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩,?_,out.target,left,sym,?_,?_,?_⟩
  · have len := congrArg List.length suffix
    rw [erase,List.length_map] at len
    rw [out.p,List.length_append,List.length_cons,len]; omega
  · apply guard (ts := xs) e sym _ text _ valid.2
    · rw [out.start]; exact input.frame fun i lo _ => high i (by omega)
    · rw [out.p,out.start]
  · rw [out.p, high _ (by omega),endTok]
  · refine ⟨us,suffix,?_⟩
    rw [out.p]
    exact stop.2.frame fun i lo _ => high i (by omega)

private def readAddr (s : St) := setReg (setReg s R.p (s.regs R.p + 3)) R.mode 5

private theorem read_start (openTok : s.regs R.name = 91) : Run rhs s B.expression (readAddr s) :=
  Run.yes (l := .vector_address) (decide_eq_true openTok)
    (Run.assign (Run.assign (Run.jump (l := .expression) Run.refl)))

theorem load (operand : ExprOperand) (env : Env d ns vs s) (dst : Fin vs.length)
    (e : Expr ns.length true) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (spell : erase ts = NamedVector.rhsTokens ns vs (.load e))
    (name : s.regs R.name = s.mem (s.regs R.p)) (target : s.regs R.target = dst.val)
    (valid : (Action.assign dst (.load e)).ok = true)
    (room : s.regs R.pc + 4*(e.expand ns.length ns.length 0).code.length < 75536) :
    Stages rhs s ts.length (Action.assign dst (.load e)) := by
  obtain ⟨_,xs,rfl,text⟩ := uncons spell
  have enter := read_start (name.trans tape.1.code)
  have here : Env d ns vs (readAddr s) :=
    ⟨env.sym, Nat.le_trans env.p (Nat.le_add_right _ _),env.pc,env.tmp⟩
  obtain ⟨t,run,out⟩ := address operand here e 5 rfl (by decide) []
    (Tape.append_iff.mp tape.2).1 text valid room
  obtain ⟨_,done⟩ := load_end out.close out.check
  refine ⟨_,enter.trans (run.trans done),⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩,
    ?_,rfl,?_⟩
  · have pos : t.regs R.p + 3 = s.regs R.p + 3 + 3*xs.length := out.p
    change t.regs R.p + 3 = s.regs R.p + 3*(xs.length + 1)
    omega
  · change [20,t.regs R.target,t.regs R.left,0] = [20,dst.val,(e.expand ns.length ns.length 0).src,0]
    rw [out.target.trans target,out.left]

private def writeAddr (s : St) := setReg (setReg s R.mode 1) R.p (s.regs R.p + 3)

private theorem write_start (s : St) : Run B.store_address s B.expression (writeAddr s) :=
  Run.assign (Run.assign (Run.jump (l := .expression) Run.refl))

theorem store (operand : ExprOperand) (env : Env d ns vs s) (src : Fin vs.length)
    (e : Expr ns.length true) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (spell : erase ts = NamedVector.tokens ns vs (.store e src))
    (valid : (Action.store e src).ok = true)
    (room : s.regs R.pc + 4*(e.expand ns.length ns.length 0).code.length < 75536) :
    Stages B.store_address s ts.length (.store e src) := by
  simp only [NamedVector.tokens, NamedVector.address, expression, List.cons_append,
    List.append_assoc] at spell
  obtain ⟨_,xs,rfl,text⟩ := uncons spell
  have here : Env d ns vs (writeAddr s) :=
    ⟨env.sym, Nat.le_trans env.p (Nat.le_add_right _ _),env.pc,env.tmp⟩
  obtain ⟨t,run,out⟩ := address operand here e 1 rfl (by decide) [.sym 61,.name (vs.get src)]
    (Tape.append_iff.mp tape.2).1 text valid room
  obtain ⟨us,rest,tail⟩ := out.tail
  obtain ⟨_,_,rfl,last⟩ := uncons rest
  obtain ⟨_,rfl⟩ := singleton last
  obtain ⟨_,done⟩ := store_end out.sym src out.close tail.1.code tail.2.1.code out.check
  refine ⟨_,(write_start s).trans (run.trans done),⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩,
    ?_,rfl,?_⟩
  · have pos : t.regs R.p + 9 = s.regs R.p + 3 + 3*xs.length := out.p
    change t.regs R.p + 9 = s.regs R.p + 3*(xs.length + 1)
    omega
  · change [21,src.val,t.regs R.left,0] = [21,src.val,(e.expand ns.length ns.length 0).src,0]
    rw [out.left]

end FormLang.Stage2.RegisterGuest.VectorExec
