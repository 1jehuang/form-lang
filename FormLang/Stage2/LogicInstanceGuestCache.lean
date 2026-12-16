import FormLang.Stage2.LogicInstanceGuestState

/-!
# `specialize` cache hits, fresh copies and return convention

The result of a call is at `resume`, before inspecting the caller's frame.
The proof keeps the actual `pc`, stack memory and zero-based loop index.
Every newly filled slot has an unambiguous, positive address. In particular
a memo hit is justified by an earlier store, not an assumed table oracle.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

structure Call (d : Plan) (s : St) (p i sp : Nat) (body : Body) : Prop where
  state : State d s
  seen : Seen d.name d.src p (body.specialize 0)
  index : s.regs R.n = i
  bound : i < d.width
  stack : s.regs R.stack = sp
  range : 6000 ≤ sp ∧ sp < 10000

structure Miss (d : Plan) (s : St) (p i sp : Nat) (body : Body) : Prop extends Call d s p i sp body where
  slot : s.regs R.slot = d.slot p i
  empty : s.mem (d.slot p i) = 0

structure Return (d : Plan) (s t : St) (p i sp : Nat) (body : Body) : Prop where
  state : State d t
  effects : Effects d s t sp (sizeOf body)
  pc : t.regs R.pc = s.regs R.pc
  index : t.regs R.n = i
  stack : t.regs R.stack = sp
  cached : t.mem (d.slot p i) = t.regs R.node
  value : Mark d t (t.regs R.node) (body.specialize (i+1))

/-- At the copy instruction, the row about to be written must yield the
proposed result in *any* extension that contains these three words. -/
structure Fresh (d : Plan) (s : St) (k a b : Nat) (x : Formula) : Prop where
  small : k < 2^64 ∧ a < 2^64 ∧ b < 2^64
  make : ∀ {t p}, Grows d s t → Copy d t p k a b → Mark d t p x

variable {d : Plan} {s t u : St} {p i sp k a b : Nat} {body : Body} {x : Formula}

theorem Return.before (ret : Return d t u p i sp body) (eff : Effects d s t sp (sizeOf body))
    (pc : t.regs R.pc = s.regs R.pc) : Return d s u p i sp body :=
  ⟨ret.state,eff.trans ret.effects,ret.pc.trans pc,ret.index,ret.stack,ret.cached,ret.value⟩

theorem Mark.small (h : Mark d s p x) (st : State d s) : p < 2^64 := by
  have := (h.row st.lower).2.1
  have := st.upper
  omega

theorem Call.slot (c : Call d s p i sp body) (node : s.regs R.node = p) :
    s.mem (5000000+s.regs R.node) + s.regs R.n = d.slot p i := by
  rw [node,c.state.map c.seen.row,c.index]

private def fetch (s : St) :=
  setReg s R.slot (s.mem (5000000+s.regs R.node) + s.regs R.n)

theorem Call.cached (c : Call d s p i sp body) (node : s.regs R.node = p)
    (live : s.mem (d.slot p i) ≠ 0) :
    ∃ t, Run B.specialize s B.resume t ∧ Return d s t p i sp body ∧ t.mem = s.mem := by
  have hit : s.mem (s.mem (5000000+s.regs R.node) + s.regs R.n) ≠ 0 := by
    rwa [c.slot node]
  let t := setReg (fetch s) R.node (s.mem ((fetch s).regs R.slot))
  have eq : t.regs R.node = s.mem (d.slot p i) := congrArg s.mem (c.slot node)
  have eff : Effects d s t sp (sizeOf body) := .same rfl rfl
  refine ⟨t,.assign (.yes (decide_eq_true hit) (.assign (.jump .refl))),
    ⟨c.state.regs rfl rfl rfl rfl,eff,rfl,c.index,c.stack,eq.symm,?_⟩,rfl⟩
  rw [eq]; exact (c.state.cache c.seen c.bound live).move eff.toGrows

abbrev dispatch := B.specialize.drop 3

def inspect (s : St) := setReg (fetch s) R.tag (s.mem (s.regs R.node+524288))

theorem Call.inspect (c : Call d s p i sp body) (node : s.regs R.node = p)
    (empty : s.mem (d.slot p i) = 0) :
    Run B.specialize s dispatch (Instances.inspect s) ∧
    Miss d (Instances.inspect s) p i sp body ∧
    (Instances.inspect s).regs R.node = p ∧ (Instances.inspect s).regs R.tag = d.tag p := by
  have zero : s.mem (s.mem (5000000+s.regs R.node) + s.regs R.n) = 0 := by rwa [c.slot node]
  refine ⟨.assign (.no (decide_eq_false (fun ne => ne zero)) (.assign .refl)),
    ⟨⟨c.state.regs rfl rfl rfl rfl,c.seen,c.index,c.bound,c.stack,c.range⟩,c.slot node,empty⟩,
    node,?_⟩
  change s.mem (s.regs R.node+524288) = _
  rw [node,c.state.tag c.seen.row]

theorem Miss.regs (c : Miss d s p i sp body) (q : t.regs R.q = s.regs R.q)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (mem : t.mem = s.mem) (n : t.regs R.n = s.regs R.n)
    (stack : t.regs R.stack = s.regs R.stack) (slot : t.regs R.slot = s.regs R.slot) :
    Miss d t p i sp body :=
  ⟨⟨c.state.regs q idx out mem,c.seen,n.trans c.index,c.bound,stack.trans c.stack,c.range⟩,
    slot.trans c.slot,(congrFun mem _).trans c.empty⟩

private theorem put_effects (c : Miss d s p i sp body) (v : Nat) :
    Effects d s (store s (d.slot p i) v) sp (sizeOf body) := by
  have := Plan.slot_bounds c.seen.row c.bound
  have := d.end_start
  have := d.bounds
  have := c.range
  refine ⟨⟨Nat.le_refl _,fun j lo _ => ite_eq_right (by omega)⟩,
    fun j _ hi => ite_eq_right (by omega),?_⟩
  intro q j row bound
  by_cases eq : d.slot q j = d.slot p i
  · obtain ⟨rfl,rfl⟩ := Plan.slot_inj row c.seen.row bound c.bound eq
    exact .inr ⟨c.empty,body,c.seen,Nat.le_refl _⟩
  exact .inl (ite_eq_right eq)

private theorem put_state (c : Miss d s p i sp body) (v : Nat)
    (val : Mark d s v (body.specialize (i+1))) : State d (store s (d.slot p i) v) := by
  have := Plan.slot_bounds c.seen.row c.bound
  have := d.end_start
  refine c.state.update rfl rfl (Nat.le_refl _) c.state.upper c.state.aligned
    (fun j zone => ite_eq_right (by omega)) (fun j lo hi => False.elim (Nat.not_lt.mpr lo hi)) ?_
  intro q j z seen bound diff
  by_cases eq : d.slot q j = d.slot p i
  · obtain ⟨rfl,rfl⟩ := Plan.slot_inj seen.row c.seen.row bound c.bound eq
    cases specialize_inj (c.seen.unique seen)
    change Mark d _ (Isa.upd _ _ _ _) _
    rw [Isa.upd,ite_eq_left rfl]
    exact val.move (put_effects c v).toGrows
  exact False.elim (diff (ite_eq_right eq))

theorem Miss.cache (c : Miss d s p i sp body)
    (val : Mark d s (s.regs R.node) (body.specialize (i+1))) :
    ∃ t, Run B.cache s B.resume t ∧ Return d s t p i sp body := by
  have run : Run B.cache s B.resume (store s (s.regs R.slot) (s.regs R.node)) :=
    .store (.label .refl)
  rw [c.slot] at run
  have eff := put_effects c (s.regs R.node)
  exact ⟨_,run,put_state c _ val,eff,rfl,c.index,c.stack,ite_eq_left rfl,val.move eff.toGrows⟩

private def appendCopy (s : St) : St :=
  let p := s.regs R.out
  let m := Isa.upd (Isa.upd (Isa.upd s.mem (p+524288) (s.regs R.tag))
    (p+524289) (s.regs R.a)) (p+524290) (s.regs R.b)
  setReg (setReg {s with mem := m} R.node p) R.out (p+3)

private theorem append_other (j : Nat)
    (other : j < s.regs R.out + 524288 ∨ s.regs R.out + 524291 ≤ j) :
    (appendCopy s).mem j = s.mem j := by
  simp (disch := omega) [appendCopy,setReg,ite_eq_right]

private theorem append_effects (st : State d s) (hi : sp < 10000) (budget : Nat) :
    Effects d s (appendCopy s) sp budget := by
  have := st.lower
  have := d.bounds
  have := d.end_start
  refine ⟨⟨Nat.le_add_right _ _,fun j _ upper => append_other j (.inl upper)⟩,
    fun j _ upper => append_other j (.inl (by omega)),?_⟩
  intro q j row bound
  have := Plan.slot_bounds row bound
  exact .inl (append_other _ (.inl (by omega)))

private theorem append_words (s : St) : fields (appendCopy s).mem (s.regs R.out) =
    (s.regs R.tag,s.regs R.a,s.regs R.b) := by
  simp [appendCopy,setReg,fields]

private theorem append_state (st : State d s) (room : s.regs R.out < 1298866)
    (small : s.regs R.tag < 2^64 ∧ s.regs R.a < 2^64 ∧ s.regs R.b < 2^64) :
    State d (appendCopy s) := by
  have out : (appendCopy s).regs R.out = s.regs R.out + 3 := rfl
  have := st.aligned
  have := st.lower
  have := d.bounds
  refine st.update rfl rfl (by omega) (by omega) (by omega)
    (fun j zone => append_other j (by omega)) ?_ ?_
  · intro j lo hi
    have words := append_words s
    simp only [fields,Prod.mk.injEq] at words
    have : j = s.regs R.out+524288 ∨ j = s.regs R.out+524289 ∨ j = s.regs R.out+524290 := by omega
    rcases this with rfl | rfl | rfl
    · rw [words.1]; exact small.1
    · rw [words.2.1]; exact small.2.1
    · rw [words.2.2]; exact small.2.2
  · intro q j z seen bound diff
    have := Plan.slot_bounds seen.row bound
    have := d.end_start
    exact False.elim (diff (append_other _ (.inl (by omega))))

/-- Allocation is checked *at* `copy`. No a priori successful-allocation
or stack-space hypothesis is passed by the caller. -/
theorem Miss.copy (c : Miss d s p i sp body)
    (val : Fresh d s (s.regs R.tag) (s.regs R.a) (s.regs R.b) (body.specialize (i+1)))
    (pass : ¬Rejected B.copy s) : ∃ t, Run B.copy s B.resume t ∧ Return d s t p i sp body := by
  by_cases full : s.regs R.out ≥ 1298866
  · exact False.elim (pass (.stop c.state.pending (.yes (decide_eq_true full) .refl)))
  have path : Run B.copy s B.cache (appendCopy s) :=
    .no (decide_eq_false full) (.assign (.assign (.store (.store (.store (.jump .refl))))))
  have st := append_state c.state (by omega) val.small
  have eff := append_effects c.state c.range.2 (sizeOf body)
  have empty : (appendCopy s).mem (d.slot p i) = 0 := by
    have := Plan.slot_bounds c.seen.row c.bound
    have := d.end_start
    exact (append_other _ (.inl (by omega))).trans c.empty
  have next : Miss d (appendCopy s) p i sp body :=
    ⟨⟨st,c.seen,c.index,c.bound,c.stack,c.range⟩,c.slot,empty⟩
  have value : Mark d (appendCopy s) ((appendCopy s).regs R.node) (body.specialize (i+1)) :=
    val.make eff.toGrows ⟨c.state.lower,Nat.le_refl _,c.state.aligned,append_words s⟩
  obtain ⟨t,tail,ret⟩ := next.cache value
  exact ⟨_,path.trans tail,ret.before eff rfl⟩

end FormLang.Stage2.LogicParserGuest.Instances
