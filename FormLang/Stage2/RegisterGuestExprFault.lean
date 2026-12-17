import FormLang.Stage2.RegisterGuestExpr

/-!
# Refusal inside the expression grammar

Before a guard fails, the assembler may already have written whole rows
and may have open load frames. We follow those paths rather than assume
rollback. The code prefix excludes any redirected assignment destination
that has not yet been reached. No final-space hypothesis is needed.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa NamedScalar
open NamedParse (Names expression)

variable {s t : St} {d : Dict} {ns vs : Names} {b : Bool} {n k base dest depth : Nat}
  {bs cs : List Basic}

/-- A failure can happen before reading the first token. In that case the
initial pointer itself might be out of range, but no code is written. -/
def Failed (s : St) (n : Nat) (bs : List Basic) : Prop :=
  ∃ t k part, Run B.atom s B.halt t ∧ k ≤ n ∧ List.IsPrefix part bs ∧
    Delta s t (s.regs R.sp) k part ∧ (t.regs R.pc < 75672 ∨ t.regs R.pc = s.regs R.pc)

namespace Failed

theorem over (full : 75536 ≤ s.regs R.pc) : Failed s n bs :=
  ⟨s,0,[],Run.yes (l := .halt) (decide_eq_true full) Run.refl, Nat.zero_le _, ⟨bs,rfl⟩,
    Delta.plain rfl rfl (fun _ _ => rfl) rfl, .inr rfl⟩

theorem readOne (run : Run B.atom s B.halt (read s)) (one : 1 ≤ n) : Failed s n bs := by
  refine ⟨_,1,[],run,one,⟨bs,rfl⟩,Delta.plain rfl rfl ?_ rfl,.inr rfl⟩
  intro r hr
  have p : r ≠ R.p := fun eq => hr (by rw [eq]; decide)
  have i : r ≠ R.item := fun eq => hr (by rw [eq]; decide)
  exact (ite_eq_right p).trans (ite_eq_right i)

theorem extend (h : Failed s n bs) (k : Nat) (cs : List Basic) : Failed s (n+k) (bs ++ cs) := by
  obtain ⟨u,l,part,path,le,pre,out,cap⟩ := h
  exact ⟨u,l,part,path,by omega,pre.trans ⟨cs,rfl⟩,out,cap⟩

theorem after (h : Failed t k cs) (run : Run B.atom s B.atom t) (pre : Delta s t (s.regs R.sp) n bs)
    (sp : s.regs R.sp ≤ t.regs R.sp) (pc : 10000 ≤ s.regs R.pc) (room : t.regs R.pc < 75672) :
    Failed s (n+k) (bs ++ cs) := by
  obtain ⟨u,l,part,path,le,⟨rest,eq⟩,out,cap⟩ := h
  exact ⟨u,n+l,bs++part,run.trans path,by omega,⟨rest,by rw [List.append_assoc,eq]⟩,
    pre.append (out.weaken sp) pc,.inl (by omega)⟩

/-- The attempted operator/load itself has written nothing. -/
theorem before (run : Run B.atom s B.halt t) (out : Delta s t (s.regs R.sp) n bs)
    (cap : t.regs R.pc < 75672) (i : Basic) : Failed s n (bs ++ [i]) :=
  ⟨_,n,bs,run,Nat.le_refl _,⟨[i],rfl⟩,out,.inl cap⟩

end Failed

private theorem close_full (op : s.regs R.op = 0) (close : s.mem (s.regs R.p) = 93)
    (sp : s.regs R.sp ≠ 5200) (full : 27 ≤ s.regs R.dst) (floor : Nat) :
    ∃ t, Run B.combine s B.halt t ∧ Delta s t floor 1 [] := by
  let t := setReg (minus s) R.p (s.regs R.p + 3)
  refine ⟨t,(first_close op close sp).trans ?_,Delta.plain rfl rfl ?_ rfl⟩
  · refine Run.no (decide_eq_false (not_not_intro close)) (Run.assign ?_)
    exact Run.yes (l := .halt) (decide_eq_true full) Run.refl
  · intro r hr
    have p : r ≠ R.p := fun eq => hr (by rw [eq]; decide)
    exact (ite_eq_right p).trans ((minus_delta s).regs r hr)

private theorem combine_full (op : s.regs R.op ≠ 0) (full : 27 ≤ s.regs R.dst) :
    Run B.combine s B.halt s :=
  Run.no (decide_eq_false op) (Run.yes (l := .halt) (decide_eq_true full) Run.refl)

/-- No lookahead or mode precondition is required on the enclosing
expression: rejected paths never make its final `write_value` test. -/
def Rejects (ns : Names) {b} (e : Expr ns.length b) : Prop :=
  ∀ {d : Dict} {vs : Names} {s : St} {base dest depth : Nat},
    Env d ns vs s → Context s b base depth → Text d s.mem (s.regs R.p) (expression ns e) →
    ¬(s.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base dest depth).ok = true) →
    Failed s (expression ns e).length (e.expand base dest depth).code

private theorem rejects_load {e : Expr ns.length true} (child : Rejects ns e) :
    Rejects ns (.load (b := b) e) := by
  intro d vs s base dest depth env ctx text bad
  rw [load_count]
  by_cases room : s.regs R.pc < 75536
  · rw [expression] at text
    by_cases stack : depth < 16
    · obtain ⟨t,openPath,push,env',ctx',tape⟩ := load_push env ctx text room stack
      obtain ⟨input,tail⟩ := Text.append.mp tape
      have p : t.regs R.pc = s.regs R.pc := push.pc
      have sp : s.regs R.sp ≤ t.regs R.sp := by rw [push.sp]; omega
      by_cases good : t.regs R.pc + 4*exprLast e < 75536 ∧ (e.expand base base (depth+1)).ok = true
      · have full : 27 ≤ base := by
          apply Nat.le_of_not_lt
          intro free
          apply bad
          rw [exprLast,← p]
          refine ⟨good.1,?_⟩
          simp only [Expr.expand,Bool.and_eq_true,decide_eq_true_eq]
          exact ⟨⟨stack,good.2⟩,free⟩
        have inner : t.regs R.sp ≠ 5200 := by rw [ctx'.sp]; omega
        obtain ⟨u,run,out⟩ := reduce ns e env' ctx' input good.1 (.internal (.inl inner)) good.2
        rw [internalEnd] at run
        have cap : u.regs R.pc < 75672 := out.pc ▸ expr_end_bound good.1 good.2
        have close : u.mem (u.regs R.p) = 93 := (out.look env'.lo cap).trans tail.1
        obtain ⟨v,halt,last⟩ := close_full (out.op.trans push.op) close (by rw [out.sp]; exact inner)
          (by rw [out.dst,push.dst,ctx.tmp]; exact full) (s.regs R.sp)
        have rows := push.toDelta.append (out.toDelta.weaken sp) env.pc
        exact Failed.before ((openPath.trans run).trans halt) (rows.thenPlain last env.pc)
          (by rw [last.pc]; exact cap) _
      · have stop := (child env' ctx' input good).after openPath push.toDelta sp env.pc (by omega)
        exact stop.extend 1 _
    · have full : 5248 ≤ s.regs R.sp := by rw [ctx.sp]; omega
      exact Failed.readOne ((atom_open room text.1).trans
        (Run.yes (l := .halt) (decide_eq_true full) Run.refl)) (by omega)
  · exact Failed.over (Nat.le_of_not_lt room)

private theorem rejects_bin {x : Expr ns.length true} {y : Expr ns.length false}
    (left : Rejects ns x) (right : Rejects ns y) (o : Op) : Rejects ns (.bin x o y) := by
  intro d vs s base dest depth env ctx text bad
  rw [bin_count]
  rw [bin_tokens] at text
  by_cases first : s.regs R.pc + 4*exprLast x < 75536 ∧ (x.expand base base depth).ok = true
  · obtain ⟨t,start,pend,env',ctx',rhs⟩ := left_run (reduce ns x) env ctx text first.1 first.2
    let a := x.expand base base depth
    have sp := Nat.le_of_eq pend.sp.symm
    by_cases second : t.regs R.pc + 4*exprLast y < 75536 ∧ (y.expand a.next a.next depth).ok = true
    · have full : 27 ≤ base := by
        apply Nat.le_of_not_lt
        intro free
        apply bad
        have room := second.1
        rw [pend.pc,expr_rows] at room
        refine ⟨by rw [exprLast]; omega, ?_⟩
        simp only [Expr.expand,Bool.and_eq_true,decide_eq_true_eq]
        exact ⟨⟨first.2,second.2⟩,free⟩
      obtain ⟨u,path,out⟩ := reduce ns y env' ctx' rhs second.1
        (.internal (.inr (.inl pend.op_ne))) second.2
      rw [internalEnd] at path
      have cap : u.regs R.pc < 75672 := out.pc ▸ expr_end_bound second.1 second.2
      have halt := combine_full (s := u) (by rw [out.op]; exact pend.op_ne)
        (by rw [out.dst,pend.dst,(ctx.first rfl).2]; exact full)
      exact Failed.before ((start.trans path).trans halt)
        (pend.toDelta.append (out.toDelta.weaken sp) env.pc) cap _
    · have high : t.regs R.pc < 75672 := pend.pc ▸ expr_end_bound first.1 first.2
      have stop := (right env' ctx' rhs second).after start pend.toDelta sp env.pc high
      exact stop.extend 0 _
  · have stop := left env ctx (Text.append.mp text).1 first
    rw [Expr.expand]
    exact (stop.extend 1 _).extend _ _

theorem reject (ns : Names) {b} (e : Expr ns.length b) : Rejects ns e := by
  induction e with
  | reg i =>
    intro d vs s base dest depth _ _ _ bad
    exact Failed.over (Nat.le_of_not_lt fun room => bad ⟨room,rfl⟩)
  | lit k =>
    intro d vs s base dest depth _ ctx text bad
    by_cases room : s.regs R.pc < 75536
    · have full : 27 ≤ s.regs R.tmp := by
        rw [ctx.tmp]
        exact Nat.le_of_not_lt fun free => bad ⟨room,decide_eq_true free⟩
      exact Failed.readOne ((atom_constant room text.1).trans
        (Run.yes (l := .halt) (decide_eq_true full) Run.refl)) (Nat.le_refl 1)
    · exact Failed.over (Nat.le_of_not_lt room)
  | load _ ih => exact rejects_load ih
  | bin _ op _ left right => exact rejects_bin left right op

end FormLang.Stage2.RegisterGuest.ExprExec
