import FormLang.Stage2.RegisterGuestExprScalarEdges

/-!
# First-pass scalar assignment and store

Dispatch supplies a declaration-order index for an assignment. A store
instead computes its address, keeps that register live through the RHS,
and appends a four-word `st` row. Both paths stop on the unconsumed LF.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Cmd Form MarkedRow erase)
open NamedParse (Names expression)
open NamedScalar (Expr Line Result)
open ScalarExec

variable {d : Dict} {ns vs : Names} {s : St} {ts xs ys : MarkedRow}

/-- Execute `assignment`, including the real equality test and the
expression's choice between a redirected write and a copy. -/
theorem scalar_assign (dst : Fin ns.length) (e : Expr ns.length true)
    (sym : Symbols d ns vs s.mem) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (form : Form ns ts (.scalar (.assign dst e))) (tmp : s.regs R.tmp = ns.length)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + 4*(Cmd.scalar (.assign dst e)).width < 75536)
    (ok : (Line.assign dst e).expand.ok = true) :
    ∃ t, Run B.assignment (assignStart s dst.val) B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.cmd (.scalar (.assign dst e)))) [] := by
  obtain ⟨g,xs,rfl,body⟩ := assign_shape dst e form
  rw [width] at room
  obtain ⟨tokens,tail⟩ := Tape.append_iff.mp (show Tape d s.mem (s.regs R.p+6) (xs ++ [lf])
    from tape.2.2)
  have start := assignment (s := assignStart s dst.val) tape.2.1.code
  have high : 1500000 ≤ s.regs R.p + 6 := by omega
  obtain ⟨t,run,out⟩ := expr_assign (s := afterEq (assignStart s dst.val)) dst e sym tokens body
    high pc room tmp rfl rfl tail.1.code ok
  have rows : Piece s t (Line.assign dst e).expand.code :=
    ⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩
  refine ⟨_,start.trans run,emitted d _ rows ?_⟩
  have p : t.regs R.p = s.regs R.p + 6 + 3*xs.length := out.p
  rw [List.length_cons,List.length_cons]; omega

namespace ScalarExec

/-- State at the second `expression` call. A computed address consumes a
slot, but an address held in a named register need not consume any slot. -/
structure Live (d : Dict) (ns vs : Names) (s t : St) (n : Nat) (ys : MarkedRow) (a : Result) : Prop
    extends Piece s t a.code where
  p : t.regs R.p = s.regs R.p + 3 + 3*n + 6
  sym : Symbols d ns vs t.mem
  tape : Tape d t.mem (t.regs R.p) (ys ++ [lf])
  mode : t.regs R.mode = 2
  target : t.regs R.target = a.src
  tmp : t.regs R.tmp = a.next

theorem address_call {g h : Bool} (addr val : Expr ns.length true) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p + 3) (xs ++ (.sym 93,g) :: (.sym 61,h) :: (ys ++ [lf])))
    (text : erase xs = expression ns addr) (body : erase ys = expression ns val)
    (tmp : s.regs R.tmp = ns.length) (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + 4*exprLast addr < 75536)
    (ok : (addr.expand ns.length ns.length 0).ok = true) :
    ∃ t, Run B.store_address s B.expression t ∧ Live d ns vs s t xs.length ys
      (addr.expand ns.length ns.length 0) := by
  obtain ⟨input,tail⟩ := Tape.append_iff.mp tape
  have close : s.mem (s.regs R.p + 3 + 3*xs.length) = 93 := tail.1.code
  have stop : s.mem (s.regs R.p + 3 + 3*xs.length) ≠ 43 ∧
      s.mem (s.regs R.p + 3 + 3*xs.length) ≠ 45 := by rw [close]; decide
  have high : 1500000 ≤ s.regs R.p + 3 := by omega
  obtain ⟨t,run,out,left,next⟩ := expr_operand_last (s := addrStart s) addr ns.length 1 sym input
    text high pc room tmp rfl (by decide) stop ok
  have endPC : t.regs R.pc < 75672 := by rw [out.pc]; exact expr_end_bound room ok
  have same (i : Nat) (low : 1500000 ≤ i) : t.mem i = s.mem i :=
    out.same _ (.inr (by omega)) (.inr (by omega))
  have p : t.regs R.p = s.regs R.p + 3 + 3*xs.length := out.p
  have sym' := sym.frame (n := t.mem) (fun i l _ => same i (by omega))
  have tail' : Tape d t.mem (t.regs R.p) ((.sym 93,g) :: (.sym 61,h) :: (ys ++ [lf])) := by
    rw [p]; exact tail.frame fun i l _ => same i (by omega)
  have rhs := source_scalar val sym' tail'.2.2 body
  have edge := store_rhs (s := t) tail'.1.code tail'.2.1.code rhs
  refine ⟨_, ((store_start s).trans run).trans edge,
    ⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩,?_,sym',tail'.2.2,rfl,left,next⟩
  exact congrArg (·+6) p

theorem value_call (val : Expr ns.length true) (base target : Nat) (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ys ++ [lf])) (body : erase ys = expression ns val)
    (tmp : s.regs R.tmp = base) (dest : s.regs R.target = target) (mode : s.regs R.mode = 2)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + 4*exprLast val < 75536) (ok : (val.expand base base 0).ok = true) :
    ∃ t, Run B.expression s B.next_line t ∧ Piece s t ((val.expand base base 0).code ++
      [.st target (val.expand base base 0).src]) ∧ t.regs R.p = s.regs R.p + 3*ys.length := by
  obtain ⟨input,tail⟩ := Tape.append_iff.mp tape
  have endLF : s.mem (s.regs R.p + 3*ys.length) = 10 := tail.1.code
  obtain ⟨t,run,out,left,_⟩ := expr_operand_last val base 2 sym input body lo pc room tmp mode
    (by decide) ⟨by omega,by omega⟩ ok
  have rows : Piece s t (val.expand base base 0).code :=
    ⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩
  obtain ⟨u,edge,st,p⟩ := store_finish (out.target.trans dest) left
  exact ⟨_,run.trans edge,rows.append st pc,p.trans out.p⟩

end ScalarExec

/-- The first call leaves the address in `left`. The second uses its own
`left`, without overwriting the address copied to `target`. -/
theorem scalar_store (addr val : Expr ns.length true)
    (sym : Symbols d ns vs s.mem) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (form : Form ns ts (.scalar (.store addr val))) (tmp : s.regs R.tmp = ns.length)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (room : s.regs R.pc + 4*(Cmd.scalar (.store addr val)).width < 75536)
    (ok : (Line.store addr val).expand.ok = true) :
    ∃ t, Run B.store_address s B.next_line t ∧
      Emitted s t ts (Wire.words d (Wire.cmd (.scalar (.store addr val)))) [] := by
  obtain ⟨xs,ys,g,h,rfl,text,body⟩ := store_shape addr val form
  simp only [List.cons_append,List.append_assoc] at tape
  simp only [Line.expand,Bool.and_eq_true] at ok
  simp only [width,Line.expand,List.length_append,List.length_singleton] at room
  let a := addr.expand ns.length ns.length 0
  have aRoom : s.regs R.pc + 4*a.code.length < 75536 := by unfold a; omega
  obtain ⟨t,path,live⟩ := address_call addr val sym tape.2 text body tmp lo pc
    (expr_last_of_total addr aRoom) ok.1
  have bRoom : t.regs R.pc + 4*(val.expand a.next a.next 0).code.length < 75536 := by
    rw [live.pc]; unfold a; omega
  obtain ⟨u,run,rows,p⟩ := value_call val a.next a.src live.sym live.tape body live.tmp live.target
    live.mode (by rw [live.p]; omega) (by rw [live.pc]; omega) (expr_last_of_total val bRoom) ok.2
  have all := live.toPiece.append rows pc
  rw [← List.append_assoc] at all
  refine ⟨u,path.trans run,emitted d _ all ?_⟩
  simp only [List.length_cons,List.length_append,p,live.p]
  omega

end FormLang.Stage2.RegisterGuest
