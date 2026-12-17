import FormLang.Stage2.RegisterGuestVectorDirect
import FormLang.Stage2.RegisterGuestVectorMemory

/-!
# Broadcasts and the complete vector cut before reservation

Mode 6 is reached only on a single scalar token followed by LF. The
record carries the setup's *register index*, including for a literal.
There is no literal address guard on this path.
-/
namespace FormLang.Stage2.RegisterGuest.VectorExec
open NamedParse (Names Token expression)
open NamedControl (MarkedRow erase gap)
open NamedScalar (Expr)
open NamedVector (Rhs Action Form Spells rhsTokens)

variable {d : Dict} {ns vs : Names} {s : St} {ts : MarkedRow}

private def splat (s : St) := setReg (setReg (setReg s R.op 19) R.item 0) R.link 1

private theorem broadcast (operand : ExprOperand) (env : Env d ns vs s) (dst : Fin vs.length)
    (e : Expr ns.length true) {x : Token} {g : Bool}
    (tape : Tape d s.mem (s.regs R.p) [(x,g),lf]) (spell : [x] = expression ns e)
    (enter : Run rhs s B.scalar_value s) (target : s.regs R.target = dst.val)
    (valid : (e.expand ns.length ns.length 0).ok = true)
    (room : s.regs R.pc + 4*(e.expand ns.length ns.length 0).code.length < 75536) :
    ∃ t, Run rhs s B.reserve t ∧ Writes s t (e.expand ns.length ns.length 0).code ∧
      t.regs R.p = s.regs R.p + 3 ∧ t.regs R.link = 1 ∧
      payload t = [19,dst.val,(e.expand ns.length ns.length 0).src,0] := by
  have line : s.mem (s.regs R.p + 3) = 10 := tape.2.1.code
  have call : Run B.scalar_value s B.expression (setReg s R.mode 6) :=
    Run.no (decide_eq_false (not_not_intro line)) (Run.assign (Run.jump (l := .expression) Run.refl))
  have stop : s.mem (s.regs R.p + 3) ≠ 43 ∧ s.mem (s.regs R.p + 3) ≠ 45 := by rw [line]; decide
  obtain ⟨t,run,out,left,_⟩ := operand (s := setReg s R.mode 6) (ts := [(x,g)]) e ns.length 6
    env.sym ⟨tape.1,trivial⟩ spell env.p env.pc room env.tmp rfl (by decide) stop valid
  have done : Run B.broadcast t B.reserve (splat t) :=
    Run.assign (Run.assign (Run.label (single _)))
  refine ⟨_,((enter.trans call).trans run).trans done,
    ⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩,out.p,rfl,?_⟩
  change [19,t.regs R.target,t.regs R.left,0] = _
  rw [out.target.trans target,left]

private theorem assign (operand : ExprOperand) (env : Env d ns vs s) (dst : Fin vs.length)
    (r : Rhs ns.length vs.length) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (spell : erase ts = rhsTokens ns vs r)
    (tight : (Action.assign dst r).shift = true → gap (ts.drop 2) = false)
    (name : s.regs R.name = s.mem (s.regs R.p)) (target : s.regs R.target = dst.val)
    (valid : (Action.assign dst r).ok = true)
    (room : s.regs R.pc + 4*(Action.assign dst r).setup.code.length < 75536) :
    Stages rhs s ts.length (.assign dst r) := by
  cases r with
  | mov x => exact move env.sym dst x tape spell name target
  | complement x => exact complement env.sym dst x tape spell name target
  | bin f x y =>
    rw [shift_eq] at tight
    exact binary env.sym dst x y f tape spell tight name target
  | load e => exact load operand env dst e tape spell name target valid room
  | reg i =>
    obtain ⟨g,rfl⟩ := singleton spell
    have tok := name.trans tape.1.name.1
    have lo : 2000000 ≤ s.regs R.name := by rw [tok]; exact (env.sym.bounds _ tape.1.name.2).1
    have home : s.mem (s.regs R.name + 3) < 33 := by
      rw [tok,env.sym.scalar]; have := env.sym.table.2.1; omega
    obtain ⟨t,run,w,pos,slots,record⟩ := broadcast operand env dst (.reg i)
      (g := g) (x := .name (ns.get i)) tape rfl (scalar lo home) target rfl room
    exact ⟨t,run,w,pos,slots,record⟩
  | lit v =>
    obtain ⟨g,rfl⟩ := singleton spell
    have enter := literal (name.trans tape.1.code)
    have ok : ns.length < 27 := Nat.lt_succ_of_le env.sym.table.2.1
    obtain ⟨t,run,w,pos,slots,record⟩ := broadcast operand env dst (.lit v)
      (g := g) (x := .lit v.val) tape rfl enter target (decide_eq_true ok) room
    exact ⟨t,run,w,pos,slots,record⟩

/-- Every accepted vector spelling produces its own setup, exact record
and positive reservation count. This cut does not yet require metadata
space or a bound on the number of rows to be reserved. -/
theorem stage (operand : ExprOperand) (env : Env d ns vs s) (a : Action ns.length vs.length)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf])) (form : Form ns vs ts (.vector a))
    (valid : a.ok = true) (room : s.regs R.pc + 4*a.setup.code.length < 75536)
    (name : s.regs R.name = s.mem (s.regs R.p)) : Stages (vectorStart a) s ts.length a := by
  change Spells ns vs ts a at form
  obtain ⟨spell,_,tight⟩ := form
  cases a with
  | store e src => exact store operand env src e tape spell valid room
  | assign dst r =>
    obtain ⟨_,_,rfl,tail⟩ := uncons spell
    obtain ⟨_,_,rfl,text⟩ := uncons tail
    have field : s.mem (s.regs R.name + 3) = 33 + dst.val := by
      rw [name,tape.1.name.1,env.sym.vector]
    exact prepend field tape.2.1.code (assign operand (env.rhs dst.val) dst r
      tape.2.2 text tight rfl rfl valid room)

end FormLang.Stage2.RegisterGuest.VectorExec
