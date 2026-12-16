import FormLang.Stage2.LogicInstanceGuestStack

/-! Induction over a template, following the guest's *iterative* control
flow. A shared subterm can be computed on the left and read from the memo
row on the right. No assumption that different syntax has different IDs. -/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

variable {d : Plan} {s : St} {p i sp k a b : Nat} {body x y : Body}

private def Visit (d : Plan) (body : Body) := ∀ {s p i sp}, Call d s p i sp body →
  s.regs R.node = p → ¬Rejected B.specialize s →
  ∃ t, Run B.specialize s B.resume t ∧ Return d s t p i sp body

private def VisitMiss (d : Plan) (body : Body) := ∀ {s p i sp}, Miss d s p i sp body →
  s.regs R.node = p → s.regs R.tag = d.tag p → ¬Rejected dispatch s →
  ∃ t, Run dispatch s B.resume t ∧ Return d s t p i sp body

private theorem visit (go : VisitMiss d body) : Visit d body := by
  intro s p i sp call node pass
  by_cases empty : s.mem (d.slot p i) = 0
  · obtain ⟨path,c,ptr,tag⟩ := call.inspect node empty
    obtain ⟨t,tail,ret⟩ := go c ptr tag (noReject pass path)
    exact ⟨t,path.trans tail,ret.before (.same rfl rfl) rfl⟩
  · obtain ⟨t,path,ret,_⟩ := call.cached node empty
    exact ⟨t,path,ret⟩

private theorem visit_atom (x : Nat) : VisitMiss d (.atom x) := by
  intro s p i sp c node tag _
  have seen : Seen d.name d.src p (.atom x) := c.seen
  have eq : s.regs R.tag = 0 := by
    cases seen with
    | atom orig => exact tag.trans (congrArg Prod.fst orig.words)
  have path : Run dispatch s B.cache s := .yes (decide_eq_true eq) .refl
  have value : Mark d s (s.regs R.node) (.atom x) := .original (node.symm ▸ seen)
  obtain ⟨t,tail,ret⟩ := c.cache value
  exact ⟨t,path.trans tail,ret⟩

private def predArgs (s : St) :=
  setReg (setReg s R.a (s.mem (s.regs R.node+524289))) R.b (s.regs R.n+1)

private theorem visit_pred (x : Nat) : VisitMiss d (.pred x) := by
  intro s p i sp c node tag pass
  have seen : Seen d.name d.src p (.indexed x 0) := c.seen
  cases seen with
  | @pred _ a _ orig atom =>
    have eq : s.regs R.tag = 4 := tag.trans (congrArg Prod.fst orig.words)
    have path : Run dispatch s B.copy (predArgs s) :=
      .no (decide_eq_false (show s.regs R.tag ≠ 0 by omega)) (.yes (decide_eq_true eq)
        (.assign (.assign (.jump .refl))))
    have args : Miss d (predArgs s) p i sp (.pred x) := c.regs rfl rfl rfl rfl rfl rfl rfl
    have fresh : Fresh d (predArgs s) ((predArgs s).regs R.tag) ((predArgs s).regs R.a)
        ((predArgs s).regs R.b) (.indexed x (i+1)) := by
      change Fresh _ _ (s.regs R.tag) (s.mem (s.regs R.node+524289)) (s.regs R.n+1) _
      rw [eq,node,(c.state.read orig (by decide)).2.1,c.index]
      have sm := Mark.small (.original atom) c.state
      have slots := Plan.slot_bounds c.seen.row c.bound
      have := d.end_start
      unfold Plan.slot at slots
      exact ⟨⟨by decide,sm,by omega⟩,fun _ copy => .pred copy atom⟩
    obtain ⟨t,tail,ret⟩ := args.copy fresh (noReject pass path)
    exact ⟨t,path.trans tail,ret.before (.same rfl rfl) rfl⟩

private inductive Op where | imp | conj

private def Op.tag : Op → Nat | .imp => 1 | .conj => 2
private def Op.join : Op → Body → Body → Body | .imp => .imp | .conj => .conj

private theorem Op.kind (op : Op) : op.tag = 1 ∨ op.tag = 2 := by
  cases op
  · exact .inl rfl
  · exact .inr rfl

private theorem Op.smaller (op : Op) (x y : Body) :
    sizeOf x < sizeOf (op.join x y) ∧ sizeOf y < sizeOf (op.join x y) := by
  cases op <;> simp [join] <;> omega

private theorem Op.invert {op : Op} (seen : Seen d.name d.src p ((op.join x y).specialize 0)) :
    ∃ a b, Original d.src p op.tag a b ∧ Seen d.name d.src a (x.specialize 0) ∧
      Seen d.name d.src b (y.specialize 0) := by
  cases op <;> simp only [join,Body.specialize] at seen
  · cases seen with | imp r l r' => exact ⟨_,_,r,l,r'⟩
  · cases seen with | conj r l r' => exact ⟨_,_,r,l,r'⟩

private theorem Op.reuse {op : Op} (orig : Original d.src p op.tag a b)
    (left : Mark d s a (x.specialize i)) (right : Mark d s b (y.specialize i))
    (la : d.RowAt a) (rb : d.RowAt b) : Mark d s p ((op.join x y).specialize i) := by
  cases op
  · exact .original (.imp orig (left.old la) (right.old rb))
  · exact .original (.conj orig (left.old la) (right.old rb))

private theorem Op.fresh (op : Op) (st : State d s) (left : Mark d s a (x.specialize i))
    (right : Mark d s b (y.specialize i)) : Fresh d s op.tag a b ((op.join x y).specialize i) := by
  refine ⟨⟨by cases op <;> decide,left.small st,right.small st⟩,?_⟩
  intro t q grow copy
  cases op
  · exact .imp copy (left.move grow) (right.move grow)
  · exact .conj copy (left.move grow) (right.move grow)

private theorem compare_run (s : St) :
    (Run compareChildren s B.cache s ∧ s.regs R.a = s.mem (s.regs R.node+524289) ∧
      s.regs R.b = s.mem (s.regs R.node+524290)) ∨ Run compareChildren s B.changed s := by
  by_cases lhs : s.regs R.a = s.mem (s.regs R.node+524289)
  · have no := decide_eq_false (show ¬s.regs R.a ≠ s.mem (s.regs R.node+524289) from fun ne => ne lhs)
    by_cases rhs : s.regs R.b = s.mem (s.regs R.node+524290)
    · exact .inl ⟨.no no (.yes (decide_eq_true rhs) .refl),lhs,rhs⟩
    exact .inr (.no no (.no (decide_eq_false rhs) (.label .refl)))
  exact .inr (.yes (decide_eq_true lhs) .refl)

private theorem rebuild {op : Op} (c : Miss d s p i sp (op.join x y))
    (orig : Original d.src p op.tag a b) (node : s.regs R.node = p)
    (la : d.RowAt a) (rb : d.RowAt b)
    (left : Mark d s (s.regs R.a) (x.specialize (i+1)))
    (right : Mark d s (s.regs R.b) (y.specialize (i+1))) (pass : ¬Rejected compareChildren s) :
    ∃ t, Run compareChildren s B.resume t ∧ Return d s t p i sp (op.join x y) := by
  have kind := op.kind
  obtain ⟨tag,l,r⟩ := c.state.read orig (by omega)
  rcases compare_run s with ⟨path,eq,eq'⟩ | changed
  · rw [node,l] at eq
    rw [node,r] at eq'
    rw [eq] at left
    rw [eq'] at right
    have val := Op.reuse orig left right la rb
    obtain ⟨t,tail,ret⟩ := c.cache (node.symm ▸ val)
    exact ⟨t,path.trans tail,ret⟩
  · let u := setReg s R.tag (s.mem (s.regs R.node + 524288))
    have path : Run compareChildren s B.copy u := changed.trans (.assign (.label .refl))
    have next : Miss d u p i sp (op.join x y) := c.regs rfl rfl rfl rfl rfl rfl rfl
    have grow : Grows d s u := ⟨Nat.le_refl _,fun _ _ _ => rfl⟩
    have fresh : Fresh d u (u.regs R.tag) (u.regs R.a) (u.regs R.b)
        ((op.join x y).specialize (i+1)) := by
      change Fresh _ _ (s.mem (s.regs R.node+524288)) (s.regs R.a) (s.regs R.b) _
      rw [node,tag]
      exact op.fresh next.state (left.move grow) (right.move grow)
    obtain ⟨t,tail,ret⟩ := next.copy fresh (noReject pass path)
    exact ⟨t,path.trans tail,ret.before (.same rfl rfl) rfl⟩

private theorem pair (op : Op) (lhs : Visit d x) (rhs : Visit d y) : VisitMiss d (op.join x y) := by
  intro s p i sp c node tag pass
  obtain ⟨a,b,orig,l,r⟩ := Op.invert c.seen
  have kind := op.kind
  obtain ⟨s₁,push,f₁,n₁⟩ := c.push node orig kind (tag.trans (congrArg Prod.fst orig.words)) pass
  obtain ⟨s₂,run₁,ret₁⟩ := lhs (f₁.call c.bound l) n₁ (noReject pass push)
  have left := f₁.returned ret₁
  have first := push.trans run₁
  obtain ⟨s₃,go,f₂,n₂⟩ := left.right orig (by omega)
  obtain ⟨s₄,run₂,ret₂⟩ := rhs (f₂.call c.bound r) n₂ (noReject pass (first.trans go))
  have right := f₂.returned ret₂
  obtain ⟨sx,sy⟩ := op.smaller x y
  have empty := (right.parent c.seen c.bound sy).trans
    ((left.parent c.seen c.bound sx).trans c.empty)
  obtain ⟨s₅,pop,miss,parent,va,vb,pc,mem,out⟩ := right.pop (ret₁.value.pos ret₁.state)
    c.seen c.bound empty
  have path := (((first.trans go).trans run₂).trans pop)
  have last : Effects d s₄ s₅ sp (sizeOf (op.join x y)) := .same mem out
  have lval := (ret₁.value.move right.toGrows).move last.toGrows
  have rval := ret₂.value.move last.toGrows
  rw [← va] at lval
  rw [← vb] at rval
  obtain ⟨t,tail,ret⟩ := rebuild miss orig parent l.row r.row lval rval (noReject pass path)
  have eff := (left.toEffects.weaken (Nat.le_refl _) (Nat.le_of_lt sx)).trans
    (right.toEffects.weaken (Nat.le_refl _) (Nat.le_of_lt sy))
  exact ⟨t,path.trans tail,ret.before (eff.trans last) (pc.trans (right.pc.trans left.pc))⟩

private theorem traversal (d : Plan) (b : Body) : Visit d b := by
  induction b with
  | atom x => exact visit (visit_atom x)
  | pred x => exact visit (visit_pred x)
  | imp _ _ l r => exact visit (pair .imp l r)
  | conj _ _ l r => exact visit (pair .conj l r)

/-- Without assuming acceptance, either an actual guard fails leaving the
publication length at zero, or the iterative traversal returns a marked
instance and a persistent cache entry. -/
theorem specialize (c : Call d s p i sp body) (node : s.regs R.node = p) :
    Rejected B.specialize s ∨ ∃ t, Run B.specialize s B.resume t ∧ Return d s t p i sp body := by
  by_cases bad : Rejected B.specialize s
  · exact .inl bad
  exact .inr (traversal d body c node bad)

end FormLang.Stage2.LogicParserGuest.Instances
