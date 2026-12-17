import FormLang.Stage2.RegisterGuestMalformedExprAtom

/-!
# Malformed scalar operands in the running register assembler

The syntax alternative stops only at non-arithmetic lookahead. It does
not promise resources for a successful run. A failure alternative always
contains an actual slot 8 path, preserving both publication words.
-/
namespace FormLang.Stage2.RegisterGuest
open NamedScalar ExprExec
open NamedControl (MarkedRow erase)
open NamedParse (Names expression)

variable {d : Dict} {ns vs : Names} {ts xs ys : MarkedRow} {s : St}

namespace ExprExec.Malformed
variable {base depth : Nat} {g : Bool} {o : Op}

/-- A plus or minus after a spelled prefix forces another atom. Execute
the prefix through `operator` before using that atom's failure path. -/
private theorem right_atom (env : Env d ns vs s) (ctx : Context s true base depth)
    (e : Expr ns.length true) (spell : erase xs = expression ns e)
    (tape : Tape d s.mem (s.regs R.p) (xs ++ (.sym (byte o),g) :: (ys ++ [lf])))
    (rhs : Atom d ns vs ys) :
    (∃ (zs ws : MarkedRow) (y : Expr ns.length false), ys = zs ++ ws ∧ erase zs = expression ns y) ∨
      Halt s := by
  have text := Text.ofTape tape
  rw [show erase (xs ++ (.sym (byte o),g) :: (ys ++ [lf])) =
    expression ns e ++ .sym (byte o) :: erase (ys ++ [lf]) by rw [← spell]; simp [erase]] at text
  obtain ⟨room,ok⟩ | fault := guards env ctx (Text.append.mp text).1
  · obtain ⟨t,path,pend,env',ctx',_⟩ := left_run (reduce ns e) env ctx text room ok
    have cap : t.regs R.pc < 75672 := pend.pc ▸ expr_end_bound room ok
    have tail := (Tape.append_iff.mp tape).2.2
    have input : Tape d t.mem (t.regs R.p) (ys ++ [lf]) := by
      apply tail_tape pend.toDelta env.lo cap
      rw [length_eq spell,Nat.mul_succ,← Nat.add_assoc]
      exact tail
    exact (rhs env' ctx' input).imp_right fun bad => bad.before path pend.toDelta cap
  · exact .inr fault

private theorem lookahead (v : Nat) : (v ≠ 43 ∧ v ≠ 45) ∨ ∃ op, v = byte op := by
  by_cases add : v = 43
  · exact .inr ⟨.add,add⟩
  by_cases sub : v = 45
  · exact .inr ⟨.sub,sub⟩
  exact .inl ⟨add,sub⟩

/-- Grow the left-associated prefix. Only the remaining suffix decreases
here, since the accumulated expression starts at the original cursor. -/
private theorem fold_more (env : Env d ns vs s) (ctx : Context s true base depth)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (atoms : ∀ us : MarkedRow, us.length ≤ ts.length → Atom d ns vs us)
    {xs ys : MarkedRow} (e : Expr ns.length true) (row : ts = xs ++ ys)
    (spell : erase xs = expression ns e) : Prefix ns s ts ∨ Halt s := by
  obtain stop | ⟨op,tok⟩ := lookahead (s.mem (s.regs R.p + 3*xs.length))
  · exact .inl ⟨xs,ys,e,row,spell,stop⟩
  have input := tape
  rw [row,List.append_assoc] at input
  obtain ⟨gap,us,rfl⟩ := punctuation env.sym (Tape.append_iff.mp input).2 tok
    (by cases op <;> decide) (by cases op <;> decide)
  have le : us.length ≤ ts.length := by rw [row,List.length_append,List.length_cons]; omega
  obtain ⟨zs,ws,y,rfl,rhs⟩ | fault := right_atom env ctx e spell input (atoms us le)
  · refine fold_more (xs := xs ++ (.sym (byte op),gap) :: zs) (ys := ws) env ctx tape atoms
      (.bin e op y) ?_ ?_
    · rw [row,List.append_assoc,List.cons_append]
    · rw [bin_tokens,← spell,← rhs]; simp [erase]
  · exact .inr fault
termination_by ys.length
decreasing_by subst_vars; rw [List.length_cons,List.length_append]; omega

/-- Induction on tape length accounts for loads inside both the initial
operand and every pending right operand of the fold. -/
theorem progress (ts : MarkedRow) : Progress d ns vs ts := by
  suffices all : ∀ k, ∀ us : MarkedRow, us.length < k → Progress d ns vs us from
    @all _ ts (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro us short; omega
  | succ k ih =>
    intro us short s base depth env ctx tape
    have atoms (zs : MarkedRow) (le : zs.length ≤ us.length) : Atom d ns vs zs :=
      classify_atom fun ws smaller => ih ws (by omega)
    obtain ⟨xs,ys,e,row,spell⟩ | fault := atoms us (Nat.le_refl _) env ctx tape
    · exact fold_more env ctx tape atoms e row spell
    · exact .inr fault

end ExprExec.Malformed

/-- Any caller mode, including assignment. No upper bound on `pc` or
`tmp` is assumed: the assembler may refuse before finishing the prefix. -/
theorem expr_prefix_or_halt (sym : Symbols d ns vs s.mem)
    (tape : Tape d s.mem (s.regs R.p) (ts ++ [lf]))
    (lo : 1500000 ≤ s.regs R.p) (pc : 10000 ≤ s.regs R.pc) :
    (∃ (xs ys : MarkedRow) (e : Expr ns.length true), ts = xs ++ ys ∧ erase xs = expression ns e ∧
      s.mem (s.regs R.p + 3*xs.length) ≠ 43 ∧ s.mem (s.regs R.p + 3*xs.length) ≠ 45) ∨
    ∃ t, Run B.expression s B.halt t ∧ t.mem 524285 = s.mem 524285 ∧ t.mem 524287 = s.mem 524287 := by
  have env : Env d ns vs (entryState s) := ⟨sym,lo,pc⟩
  have ctx : Context (entryState s) true (s.regs R.tmp) 0 := ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩
  obtain found | ⟨t,halt,split,total⟩ := Malformed.progress ts env ctx tape
  · exact .inl found
  · exact .inr ⟨_,(entry_run _).trans halt,split,total⟩

end FormLang.Stage2.RegisterGuest
