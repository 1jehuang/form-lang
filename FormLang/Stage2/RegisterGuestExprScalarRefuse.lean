import FormLang.Stage2.RegisterGuestExprScalar
import FormLang.Stage2.RegisterGuestExprRefuse
import FormLang.Stage2.RegisterGuestDispatch

/-!
# Resource refusal at the scalar statement cuts

The expression itself need not fail when the statement is too long: the
load, arithmetic, copy or store tail may cross the limit after the last
atom. In that case follow the actual LF and `next_line` guard. Neither
case publishes a size, and no rollback of earlier output is assumed.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedControl (Cmd Form MarkedRow)
open NamedParse (Names)
open NamedScalar (Expr Line)
open ScalarExec

variable {s t : St} {d : Dict} {ns vs : Names} {ts : MarkedRow}

private theorem tail_over {bs : List Isa.Basic} (out : Piece s t bs)
    (limit : 75536 ≤ t.regs R.pc) (cap : t.regs R.pc < 75676)
    (high : 1500000 ≤ t.regs R.p) (lfEnd : s.mem (t.regs R.p) = 10) :
    ∃ u, Run B.next_line t B.halt u ∧ u.mem 524285 = s.mem 524285 ∧ u.mem 524287 = s.mem 524287 := by
  have same (i : Nat) (lo : 75676 ≤ i) : t.mem i = s.mem i :=
    out.same _ (.inr (by omega)) (.inr (by omega))
  exact ⟨_,Dispatch.full ((same _ (by omega)).trans lfEnd) limit,
    same _ (by decide),same _ (by decide)⟩

private theorem copy_bound (dst : Fin ns.length) (e : Expr ns.length true) (homes : ns.length ≤ 26)
    (room : s.regs R.pc + 4*exprLast e < 75536) (ok : (e.expand ns.length dst.val 0).ok = true) :
    (Line.assign dst e).expand.ok = true ∧
      s.regs R.pc + 4*(Line.assign dst e).expand.code.length < 75676 := by
  rw [Line.expand]
  split
  · refine ⟨decide_eq_true (show ns.length < 27 by omega),?_⟩
    change s.regs R.pc + 4*2 < 75676
    omega
  · exact ⟨ok,Nat.lt_trans (expr_end_bound room ok) (by decide)⟩

theorem scalar_assign_refuse (dst : Fin ns.length) (e : Expr ns.length true)
    (sym : Symbols d ns vs s.mem) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (form : Form ns ts (.scalar (.assign dst e))) (tmp : s.regs R.tmp = ns.length)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (bad : ¬(s.regs R.pc + 4*(Cmd.scalar (.assign dst e)).width < 75536 ∧
      (Line.assign dst e).expand.ok = true)) :
    ∃ t, Run B.assignment (assignStart s dst.val) B.halt t ∧
      t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  obtain ⟨g,xs,rfl,body⟩ := assign_shape dst e form
  obtain ⟨tokens,tail⟩ := Tape.append_iff.mp (show Tape d s.mem (s.regs R.p+6) (xs ++ [lf])
    from tape.2.2)
  have start := assignment (s := assignStart s dst.val) tape.2.1.code
  have high : 1500000 ≤ s.regs R.p + 6 := by omega
  let a := afterEq (assignStart s dst.val)
  by_cases good : s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand ns.length dst.val 0).ok = true
  · obtain ⟨ok,cap⟩ := copy_bound (ns := ns) dst e sym.table.2.1 good.1 good.2
    obtain ⟨t,run,out⟩ := expr_assign_last (s := a) dst e sym tokens body high pc good.1 tmp rfl rfl
      tail.1.code ok
    have rows : Piece s t (Line.assign dst e).expand.code :=
      ⟨out.pc,out.cursor,out.count,out.gap,out.code,out.same⟩
    have p : t.regs R.p = s.regs R.p + 6 + 3*xs.length := out.p
    rw [width] at bad
    have full : 75536 ≤ t.regs R.pc := by
      rw [rows.pc]; exact Nat.le_of_not_lt (fun fit => bad ⟨fit,ok⟩)
    obtain ⟨_,halt,split,total⟩ := tail_over rows full (by rw [rows.pc]; exact cap) (by omega)
      (by rw [p]; exact tail.1.code)
    exact ⟨_,(start.trans run).trans halt,split,total⟩
  · obtain ⟨_,halt,out⟩ := expr_refuse (s := a) e ns.length dst.val sym tokens body high pc tmp good
    exact ⟨_,start.trans halt,out.split,out.total⟩

/-- Covers a fault in the address, in the RHS (including a live address
slot), and on the LF after a completed store. -/
theorem scalar_store_refuse (addr val : Expr ns.length true)
    (sym : Symbols d ns vs s.mem) (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (form : Form ns ts (.scalar (.store addr val))) (tmp : s.regs R.tmp = ns.length)
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc)
    (bad : ¬(s.regs R.pc + 4*(Cmd.scalar (.store addr val)).width < 75536 ∧
      (Line.store addr val).expand.ok = true)) :
    ∃ t, Run B.store_address s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  obtain ⟨xs,ys,g,h,rfl,text,body⟩ := store_shape addr val form
  simp only [List.cons_append,List.append_assoc] at tape
  let a := addr.expand ns.length ns.length 0
  by_cases first : s.regs R.pc + 4*exprLast addr < 75536 ∧ a.ok = true
  · obtain ⟨t,path,live⟩ := address_call addr val sym tape.2 text body tmp lo pc first.1 first.2
    have tpc : 10000 ≤ t.regs R.pc := by rw [live.pc]; omega
    have tlo : 1500000 ≤ t.regs R.p := by rw [live.p]; omega
    have top : t.regs R.pc < 75672 := live.pc ▸ expr_end_bound first.1 first.2
    have keep (i : Nat) (hi : 75672 ≤ i) : t.mem i = s.mem i :=
      live.same i (.inr (by omega)) (.inr (by omega))
    let b := val.expand a.next a.next 0
    obtain ⟨input,tail⟩ := Tape.append_iff.mp live.tape
    by_cases second : t.regs R.pc + 4*exprLast val < 75536 ∧ b.ok = true
    · obtain ⟨u,run,rows,p⟩ := value_call val a.next a.src live.sym live.tape body live.tmp live.target
        live.mode tlo tpc second.1 second.2
      have cap : u.regs R.pc < 75676 := by
        have endPC : t.regs R.pc + 4*b.code.length < 75672 := expr_end_bound second.1 second.2
        rw [rows.pc,List.length_append,List.length_singleton]
        unfold b at endPC; omega
      have all := live.toPiece.append rows pc
      rw [← List.append_assoc] at all
      have full : 75536 ≤ u.regs R.pc := by
        rw [width] at bad
        rw [all.pc]
        apply Nat.le_of_not_lt
        intro fit
        refine bad ⟨fit,?_⟩
        simp only [Line.expand,Bool.and_eq_true]
        exact ⟨first.2,second.2⟩
      obtain ⟨_,halt,split,total⟩ := tail_over rows full cap (by omega) (by rw [p]; exact tail.1.code)
      exact ⟨_,(path.trans run).trans halt,split.trans (keep _ (by decide)),
        total.trans (keep _ (by decide))⟩
    · obtain ⟨_,halt,out⟩ := expr_refuse val a.next a.next live.sym input body tlo tpc live.tmp second
      exact ⟨_,path.trans halt,out.split.trans (keep _ (by decide)),out.total.trans (keep _ (by decide))⟩
  · have high : 1500000 ≤ s.regs R.p + 3 := by omega
    obtain ⟨_,halt,out⟩ := expr_refuse (s := addrStart s) addr ns.length ns.length sym
      (Tape.append_iff.mp tape.2).1 text high pc tmp first
    exact ⟨_,(store_start s).trans halt,out.split,out.total⟩

end FormLang.Stage2.RegisterGuest
