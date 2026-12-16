import FormLang.Stage2.LogicFormulaGuestPrimary

/-!
# Right operands and physical binary joins

`&` and `->` share the same continuation at `returned`. Its inputs are
read from the popped frame and the current node, not reconstructed from a
putative source tree. The new row's lookahead is the right child's one.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope Term Token)

structure Joined (addr : Names) (d : Pass) (n : Nat) (sc : Scope) (tag : Nat)
    (xs : List Raw) (y : Term sc) (ys : List Raw) (s t : St) (f g : Table) : Prop
    extends Stay s t f g where
  out : Input addr d sc ys t g
  guard : Guard d s t (ledgers sc y)
  right : ∃ q, Value addr g d.mode d.v sc y q ∧ Hit g tag (s.regs R.node) q (t.regs R.node)
  parse : Decodes n sc (priority tag) xs y ys
  stop : Stopped tag t

variable {addr : Names} {d : Pass} {sc : Scope} {xs ys zs : List Raw} {tok : Token}
  {s t u : St} {n tag : Nat} {f g h : Table} {x y : Term sc}

theorem binary (C : Context addr) (rec : Climber addr n)
    (m : Input addr d sc (.good tok :: xs) s f) (l : Level (n+1) s) (ok : ¬Rejected B.suffix s)
    (left : Value addr f d.mode d.v sc x (s.regs R.node)) (op : tag = 1 ∨ tag = 2)
    (pre : Run B.suffix s B.formula (pushRight s tag)) :
    ∃ t g y ys, Run B.suffix s B.suffix t ∧ Joined addr d n sc tag xs y ys s t f g := by
  have step := Push.binary s tag
  have start := step.input l m (m.binding.same rfl) m.tape.tail
  obtain ⟨u,h,y,ys,inner,child⟩ := step.child l rec start (noReject ok pre)
  have run := (pre.trans inner).trans (join_run (s := u) (by rw [child.op]; exact op))
  have req : Input addr d sc ys (joinReq u) h :=
    child.out.regs rfl rfl rfl rfl rfl rfl rfl (child.out.binding.same rfl) child.out.tape
  have keep := child.pop m req.binding (.same rfl rfl rfl rfl) rfl rfl
  have code : (joinReq u).regs R.tag = tag := child.op
  have saved : (joinReq u).regs R.a = s.regs R.node := child.operand.trans (ite_eq_left rfl)
  have small : (joinReq u).regs R.tag ≤ 5 := by omega
  have root : Root addr (joinReq u) ((joinReq u).regs R.a) := by
    rw [saved]
    exact (left.grow (g := h) child.grow).root req.ready.inv
  obtain ⟨t,g,path,ready,ret⟩ := C.call req.ready root small (child.value.bound req.ready.inv)
    (r := 0) rfl (noReject ok run)
  have post := req.returned ready ret (req.binders.other ret small (by omega))
  have row := returned_hit ret
  rw [code,saved] at row
  refine ⟨t,g,y,ys,run.trans path,keep.trans (.returned req.ready ret),post,
    Guard.move child.guard rfl (returned_saved ret _ (by decide) (by decide)),
    ⟨_,child.value.grow ret.extendsTable,row⟩,child.parse,?_⟩
  unfold Stopped
  rw [returned_word ret req]
  exact child.stop

theorem Parsed.conj (lhs : Parsed addr d (n+1) sc .primary xs x (.good .amp :: ys) s t f g)
    (rhs : Joined addr d n sc 2 ys y zs t u g h) :
    Parsed addr d (n+1) sc .tight xs (.conj x y) zs s u f h := by
  obtain ⟨q,v,row⟩ := rhs.right
  refine ⟨lhs.toStay.trans rhs.toStay,rhs.out,?_,.conj (lhs.value.grow rhs.grow) v row,?_⟩
  · cases sc <;> exact Guard.append lhs.guard rhs.guard
  · intro rest good
    obtain ⟨more,eq,b⟩ := rhs.parse rest good
    obtain ⟨ts,pre,a⟩ := lhs.parse (.amp :: more) (by rw [eq]; rfl)
    exact ⟨ts,pre,.conj a b⟩

theorem Parsed.imp (lhs : Parsed addr d (n+1) sc .tight xs x (.good .arrow :: ys) s t f g)
    (rhs : Joined addr d n sc 1 ys y zs t u g h) :
    Parsed addr d (n+1) sc .loose xs (.imp x y) zs s u f h := by
  obtain ⟨q,v,row⟩ := rhs.right
  refine ⟨lhs.toStay.trans rhs.toStay,rhs.out,?_,.imp (lhs.value.grow rhs.grow) v row,?_⟩
  · cases sc <;> exact Guard.append lhs.guard rhs.guard
  · intro rest good
    obtain ⟨more,eq,b⟩ := rhs.parse rest good
    obtain ⟨ts,pre,a⟩ := lhs.parse (.arrow :: more) (by rw [eq]; rfl)
    exact ⟨ts,pre,.imp a b⟩

theorem Parsed.single (lhs : Parsed addr d (n+1) sc .primary xs x ys s t f g)
    (noAmp : word t ≠ 38) : Parsed addr d (n+1) sc .tight xs x ys s t f g := by
  refine ⟨lhs.toStay,lhs.out,lhs.guard,lhs.value,?_⟩
  intro rest good
  obtain ⟨ts,pre,a⟩ := lhs.parse rest good
  exact ⟨ts,pre,.single a (not_head lhs.out.tape good noAmp)⟩

theorem Parsed.stop (lhs : Parsed addr d (n+1) sc .tight xs x ys s t f g)
    (noArrow : word t ≠ 45) : Parsed addr d (n+1) sc .loose xs x ys s t f g := by
  refine ⟨lhs.toStay,lhs.out,lhs.guard,lhs.value,?_⟩
  intro rest good
  obtain ⟨ts,pre,a⟩ := lhs.parse rest good
  exact ⟨ts,pre,.stop a (not_head lhs.out.tape good noArrow)⟩

end FormLang.Stage2.LogicParserGuest.Climb
