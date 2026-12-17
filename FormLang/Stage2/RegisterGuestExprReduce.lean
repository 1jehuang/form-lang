import FormLang.Stage2.RegisterGuestExprStack

/-!
# Induction over the named expression grammar

A reduction starts at `atom`. It stops at `combine`, with any pending
operation still live, unless a computed assignment has already transferred
to `next_line`. This distinction lets the left fold and nested loads share
one induction even when the enclosing operation is a subtraction.
-/
namespace FormLang.Stage2.RegisterGuest.ExprExec
open Isa NamedScalar
open NamedParse (Names Row expression)

variable {d : Dict} {ns vs : Names} {s t u : St} {b bind : Bool}
  {base dest depth n k src next arg last : Nat} {bs cs : List Basic} {o : Op}

structure Context (s : St) (b : Bool) (base depth : Nat) : Prop where
  tmp : s.regs R.tmp = base
  sp : s.regs R.sp = 5200 + 3*depth
  first : b = true → s.regs R.op = 0 ∧ s.regs R.dst = base

/-- Whole expressions start on a fresh frame. The right operand instead
inherits the pending operation and may start one slot above `dst`. -/
def Handles (ns : Names) {b : Bool} (e : Expr ns.length b) : Prop :=
  ∀ {d : Dict} {vs : Names} {s : St} {base dest depth : Nat} {bind : Bool},
    Env d ns vs s → Context s b base depth → Text d s.mem (s.regs R.p) (expression ns e) →
    s.regs R.pc + 4*(e.expand base dest depth).code.length < 75536 →
    Select s (expression ns e).length base dest bind → (e.expand base dest depth).ok = true →
    ∃ t, Run B.atom s (endAt bind e.held) t ∧
      Reduced s t (expression ns e).length (e.expand base dest depth).code
        (e.expand base base depth).src (e.expand base dest depth).next

theorem load_count (ns : Names) (e : Expr ns.length true) :
    (expression ns (.load (b := b) e)).length = 1 + (expression ns e).length + 1 := by
  rw [expression,List.length_cons,List.length_append,List.length_singleton]; omega

theorem load_push (env : Env d ns vs s) (ctx : Context s b base depth) {xs : Row}
    (text : Text d s.mem (s.regs R.p) (.sym 91 :: xs)) (room : s.regs R.pc < 75536)
    (stack : depth < 16) :
    ∃ t, Run B.atom s B.atom t ∧ Pushed s t ∧ Env d ns vs t ∧
      Context t true base (depth+1) ∧ Text d t.mem (t.regs R.p) xs := by
  have sp := ctx.sp
  obtain ⟨t, run, out⟩ := push_run room text.1 (by omega)
  have room' : t.regs R.pc < 75536 := by rw [out.pc]; exact room
  refine ⟨_, run, out, out.env env room', ⟨out.tmp.trans ctx.tmp, ?_,
    fun _ => ⟨out.op, out.dst.trans ctx.tmp⟩⟩, out.text env.lo room' text.2.2⟩
  rw [out.sp]; omega

private theorem handles_load {e : Expr ns.length true} (child : Handles ns e) :
    Handles ns (.load (b := b) e) := by
  intro d vs s base dest depth bind env ctx text room sel ok
  simp only [Expr.expand, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨stack, admit⟩, space⟩ := ok
  simp only [Expr.expand,List.length_append,List.length_singleton] at room
  rw [expression] at text
  obtain ⟨t, run, push, env', ctx', tape⟩ := load_push env ctx text (by omega) stack
  obtain ⟨input, tail⟩ := Text.append.mp tape
  have room' : t.regs R.pc + 4*(e.expand base base (depth+1)).code.length < 75536 := by
    rw [push.pc]; simp only [List.length_nil,Nat.mul_zero,Nat.add_zero]; omega
  have inner : t.regs R.sp ≠ 5200 := by rw [ctx'.sp]; omega
  obtain ⟨u, path, out⟩ := child env' ctx' input room' (.internal (.inl inner)) admit
  rw [internalEnd] at path
  have cap : u.regs R.pc < 75536 := out.pc ▸ room'
  have close : u.mem (u.regs R.p) = 93 := (out.look env'.lo cap).trans tail.1
  rw [load_count] at sel ⊢
  exact load_run push out run path (by rw [ctx.sp]; omega) env.lo env.pc cap close ctx.tmp space sel

/-- The private operator tokens of the parser agree with the ASCII bytes
actually tested in `first`. -/
theorem bin_tokens (ns : Names) (x : Expr ns.length true) (op : Op) (y : Expr ns.length false) :
    expression ns (.bin x op y) = expression ns x ++ .sym (byte op) :: expression ns y := by
  cases op <;> rfl

theorem bin_count (ns : Names) (x : Expr ns.length true) (op : Op) (y : Expr ns.length false) :
    (expression ns (.bin x op y)).length = (expression ns x).length + 1 + (expression ns y).length := by
  rw [bin_tokens,List.length_append,List.length_cons]; omega

structure Pending (s t : St) (n : Nat) (bs : List Basic) (src next : Nat) (o : Op) : Prop
    extends Delta s t (s.regs R.sp) (n+1) bs where
  sp : t.regs R.sp = s.regs R.sp
  dst : t.regs R.dst = s.regs R.dst
  op : t.regs R.op = opcode o
  left : t.regs R.left = src
  tmp : t.regs R.tmp = next

theorem Pending.op_ne (p : Pending s t n bs src next o) : t.regs R.op ≠ 0 := by
  rw [p.op]; exact opcode_ne _

private theorem shift_after (left : Reduced s t n bs src next) (zero : s.regs R.op = 0)
    (pc : 10000 ≤ s.regs R.pc) (tok : t.mem (t.regs R.p) = byte o) :
    ∃ u, Run B.combine t B.atom u ∧ Pending s u n bs src next o := by
  obtain ⟨u, path, out⟩ := operator_run o (left.op.trans zero) tok
  exact ⟨u,path,left.toDelta.thenPlain (out.toDelta.weaken (Nat.le_of_eq left.sp.symm)) pc,
    out.sp.trans left.sp, out.dst.trans left.dst, out.op, out.left.trans left.item,
    out.tmp.trans left.tmp⟩

/-- Run the whole left prefix and the operator. In particular even on
an assignment the prefix cannot redirect to the named target. -/
theorem left_run {x : Expr ns.length true} {ys : Row} (left : Handles ns x)
    (env : Env d ns vs s) (ctx : Context s true base depth)
    (text : Text d s.mem (s.regs R.p) (expression ns x ++ .sym (byte o) :: ys))
    (room : s.regs R.pc + 4*(x.expand base base depth).code.length < 75536)
    (ok : (x.expand base base depth).ok = true) :
    ∃ t, Run B.atom s B.atom t ∧ Pending s t (expression ns x).length
      (x.expand base base depth).code (x.expand base base depth).src (x.expand base base depth).next o ∧
      Env d ns vs t ∧ Context t false (x.expand base base depth).next depth ∧
      Text d t.mem (t.regs R.p) ys := by
  obtain ⟨input,tail⟩ := Text.append.mp text
  have tok : s.mem (s.regs R.p + 3*(expression ns x).length) = byte o := tail.1
  have no : s.mem (s.regs R.p + 3*(expression ns x).length) ≠ 10 := by rw [tok]; exact byte_ne _
  obtain ⟨t,path,out⟩ := left env ctx input room (.internal (.inr (.inr no))) ok
  rw [internalEnd] at path
  have cap : t.regs R.pc < 75536 := out.pc ▸ room
  obtain ⟨u,edge,pend⟩ := shift_after out (ctx.first rfl).1 env.pc ((out.look env.lo cap).trans tok)
  have last : u.regs R.pc < 75536 := pend.pc ▸ room
  refine ⟨_,path.trans edge,pend,pend.env env last,
    ⟨pend.tmp,pend.sp.trans ctx.sp,by intro h; contradiction⟩, pend.text env.lo last ?_⟩
  rw [show s.regs R.p + 3*((expression ns x).length+1) =
    s.regs R.p + 3*(expression ns x).length + 3 by omega]
  exact tail.2.2

private theorem bin_run (a : Pending s t n bs src next o) (b : Reduced t u k cs arg last)
    (start : Run B.atom s B.atom t) (body : Run B.atom t B.combine u)
    (env : Env d ns vs s) (zero : s.regs R.op = 0) (dst : s.regs R.dst = base)
    (space : base < 27) (room : u.regs R.pc < 75536) (sel : Select s (n+1+k) base dest bind) :
    ∃ v, Run B.atom s (written bind) v ∧
      Reduced s v (n+1+k) (bs ++ cs ++ [o.instr dest src arg]) base (base+1) := by
  have live : u.regs R.op ≠ 0 := by rw [b.op]; exact a.op_ne
  have slot := b.dst.trans (a.dst.trans dst)
  have out := a.toDelta.append (b.toDelta.weaken (Nat.le_of_eq a.sp.symm)) env.pc
  have r : Reduced s (calcState u) (n+1+k) (bs ++ cs) base (base+1) :=
    ⟨out.thenPlain (calc_delta u) env.pc, b.sp.trans a.sp, zero.symm,
      b.dst.trans a.dst, fun h => False.elim (h zero), slot, congrArg (·+1) slot⟩
  have path := (start.trans body).trans (combine_run live (by omega))
  refine r.write (i := o.instr dest src arg) path sel env.lo env.pc room ?_
  rw [b.op,a.op,b.left a.op_ne,a.left,b.item,op_encode]

private theorem handles_bin {x : Expr ns.length true} {y : Expr ns.length false}
    (left : Handles ns x) (right : Handles ns y) (op : Op) : Handles ns (.bin x op y) := by
  intro d vs s base dest depth bind env ctx text room sel ok
  simp only [Expr.expand,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨okx,oky⟩,space⟩ := ok
  simp only [Expr.expand,List.length_append,List.length_singleton] at room
  rw [bin_tokens] at text
  obtain ⟨t,run,pend,env',ctx',rhs⟩ := left_run left env ctx text (by omega) okx
  let a := x.expand base base depth
  have room' : t.regs R.pc + 4*(y.expand a.next a.next depth).code.length < 75536 := by
    rw [pend.pc]; unfold a; omega
  obtain ⟨u,path,out⟩ := right env' ctx' rhs room' (.internal (.inr (.inl pend.op_ne))) oky
  rw [internalEnd] at path
  have cap : u.regs R.pc < 75536 := out.pc ▸ room'
  rw [bin_count] at sel ⊢
  exact bin_run pend out run path env (ctx.first rfl).1 (ctx.first rfl).2 space cap sel

/-- Induction for all resolved names, literal values, nesting and
left-associative folds, including a redirected final write. -/
theorem reduce (ns : Names) {b} (e : Expr ns.length b) : Handles ns e := by
  induction e with
  | reg i =>
    intro d vs s base dest depth bind env ctx text room _ _
    exact register i env.sym text.1 room ctx.tmp
  | lit k =>
    intro d vs s base dest depth bind env ctx text room sel ok
    simp only [Expr.expand,decide_eq_true_eq] at ok
    exact literal env.lo env.pc (by omega) text.1 (text.2.1 k.val rfl) ctx.tmp ok sel
  | load _ ih => exact handles_load ih
  | bin _ op _ left right => exact handles_bin left right op

end FormLang.Stage2.RegisterGuest.ExprExec
