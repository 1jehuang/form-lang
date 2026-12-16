import FormLang.Stage2.LogicFormulaGuestState

/-!
# A concrete two-word recursive frame

The `(` and `forall` arms write only the tag. The binary arms save both a
tag and the left pointer. This proof never reads the spare word for the
two unary arms or assumes that a new stack position was zeroed.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope Term)

structure Push (s c : St) (tag : Nat) : Prop where
  n : c.regs R.n = s.regs R.n
  indices : c.regs R.indices = s.regs R.indices
  out : c.regs R.out = s.regs R.out
  heap : c.regs R.heap = s.regs R.heap
  mode : c.regs R.mode = s.regs R.mode
  variableId : c.regs R.variableId = s.regs R.variableId
  up : sp c = sp s + 2
  tagEq : top c = tag
  rest : ∀ i, i ≠ sp s + 2 → i ≠ sp s + 3 → c.mem i = s.mem i

/-- Cut at the `returned` entry before executing the parent's continuation.
`operand` recovers the saved second word when this was a binary call. -/
structure Child (addr : Names) (d : Pass) (n : Nat) (sc : Scope) (tag : Nat)
    (xs : List Raw) (x : Term sc) (ys : List Raw) (s c t : St) (f g : Table) : Prop
    extends Frame s t f g where
  out : Input addr d sc ys t g
  stack : sp t = sp s + 2
  op : top t = tag
  operand : t.mem (sp t - 2 + 3) = c.mem (sp s + 3)
  saved : ∀ i, 6000 ≤ i → i ≤ sp s + 1 → i ≤ 6259 → t.mem i = s.mem i
  guard : Guard d s t (ledgers sc x)
  value : Value addr g d.mode d.v sc x (t.regs R.node)
  parse : Decodes n sc (priority tag) xs x ys
  stop : Stopped tag t

variable {addr : Names} {d : Pass} {sc sc' : Scope} {xs ys zs : List Raw}
  {s c t u : St} {n tag : Nat} {f g : Table} {x : Term sc}

theorem Push.parens (s : St) : Push s (push (scan s) 4) 4 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,ite_eq_left rfl,fun _ ne _ => ite_eq_right ne⟩

theorem Push.binder (s : St) : Push s (push (bindName (named s)) 3) 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,ite_eq_left rfl,fun _ ne _ => ite_eq_right ne⟩

theorem Push.binary (s : St) (tag : Nat) : Push s (pushRight s tag) tag := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,fun _ ne ne' => ?_⟩
  · change Isa.upd (Isa.upd s.mem (sp s + 2) tag) (sp s + 3) (s.regs R.node) (sp s + 2) = tag
    rw [Isa.upd,ite_eq_right (by omega)]
    exact ite_eq_left rfl
  · exact (ite_eq_right ne').trans (ite_eq_right ne)

theorem Push.frame (step : Push s c tag) (level : Level (n+1) s) : Frame s c f f := by
  have := level.lo
  have := level.room
  exact ⟨fun _ => rfl,step.mode,step.variableId,step.indices,
    step.rest _ (by omega) (by omega), step.rest _ (by omega) (by omega),
    step.rest _ (by omega) (by omega),fun i _ _ => step.rest i (by omega) (by omega),
    fun i _ _ => step.rest i (by omega) (by omega)⟩

theorem Push.input (step : Push s c tag) (level : Level (n+1) s) (m : Input addr d sc xs s f)
    (binding : Binding addr c sc') (tape : Tape s.mem addr (c.regs R.tok) d.stop ys) :
    Input addr d sc' ys c f := by
  have := level.lo
  have := level.room
  refine m.move (m.ready.frame step.n step.indices step.out step.heap ?_) (step.frame level)
    m.binders binding tape
  intro i other
  unfold Local at other
  exact step.rest i (by omega) (by omega)

/-- Invoke the strictly smaller-depth hypothesis, then read the tag and
saved word in the concrete resulting memory, not a ghost operand stack. -/
theorem Push.child (step : Push s c tag) (level : Level (n+1) s) (rec : Climber addr n)
    (m : Input addr d sc xs c f) (ok : ¬Rejected B.formula c) :
    ∃ t g x ys, Run B.formula c B.returned t ∧ Child addr d n sc tag xs x ys s c t f g := by
  have lev := level.child step.up
  obtain ⟨t,g,x,ys,run,post,stop⟩ := rec m lev ok
  have op := post.toStay.top_eq lev
  rw [step.tagEq] at post stop op
  have stack := post.stack.trans step.up
  have up := step.up
  have := level.lo
  have := level.room
  refine ⟨t,g,x,ys,run,(step.frame level).trans post.toFrame,post.out,stack,op,?_,?_,?_,
    post.value,post.parse,stop⟩
  · rw [show sp t - 2 + 3 = sp s + 3 by omega]
    exact post.saved _ (by omega) (by omega) (by omega)
  · exact fun i lo hi bound => (post.saved i lo (by omega) bound).trans
      (step.rest i (by omega) (by omega))
  · exact Guard.move post.guard (step.rest 5004 (by omega) (by omega)).symm rfl

theorem Binding.eq (a : Binding addr s sc) (b : Binding addr t sc) :
    t.regs R.binder = s.regs R.binder := by
  cases sc with
  | outer => exact Eq.trans b (Eq.symm a)
  | bound => exact b.2.trans a.2.symm

theorem Child.pop (child : Child addr d n sc tag xs x ys s c t f g)
    (m : Input addr d sc' zs s f) (post : Binding addr u sc') (fr : Frame t u g g)
    (down : sp u = sp t - 2) (same : u.mem = t.mem) : Stay s u f g :=
  ⟨child.toFrame.trans fr,by rw [down,child.stack,Nat.add_sub_cancel],m.binding.eq post,
    fun i lo hi bound => (congrFun same i).trans (child.saved i lo hi bound)⟩

end FormLang.Stage2.LogicParserGuest.Climb
