import FormLang.Stage2.LogicInstanceGuestCache

/-!
# The specialization stack, not the formula reader stack

At `resume` the saved parent is two words below `stack`. A zero rightmost
word means a first return. The result of that return is a *positive*
address, so the second return necessarily takes the other branch.
-/
namespace FormLang.Stage2.LogicParserGuest.Instances
open Radix LogicCheck Tactics

structure Stack (d : Plan) (s t : St) (p i sp saved budget : Nat) : Prop
    extends Effects d s t sp budget where
  state : State d t
  pc : t.regs R.pc = s.regs R.pc
  index : t.regs R.n = i
  pointer : t.regs R.stack = sp+2
  room : 6000 ≤ sp ∧ sp < 9000
  parentPtr : t.mem sp = p
  left : t.mem (sp+1) = saved

variable {d : Plan} {s t u : St} {p i sp v n k a b : Nat} {body : Body}

private theorem Stack.make (st : State d s) (room : 6000 ≤ sp ∧ sp < 9000)
    (q : t.regs R.q = s.regs R.q) (idx : t.regs R.indices = s.regs R.indices)
    (out : t.regs R.out = s.regs R.out) (pc : t.regs R.pc = s.regs R.pc)
    (index : t.regs R.n = i) (pointer : t.regs R.stack = sp+2)
    (par : t.mem sp = p) (left : t.mem (sp+1) = v)
    (same : ∀ j, j < sp ∨ sp+2 ≤ j → t.mem j = s.mem j) : Stack d s t p i sp v 0 := by
  have := d.bounds
  refine ⟨⟨⟨Nat.le_of_eq out.symm,fun j lo _ => same j (by omega)⟩,
    fun j _ hi => same j (.inl hi),?_⟩,st.keep q idx out (fun j zone => same j (by omega)),
    pc,index,pointer,room,par,left⟩
  intro x j row hi
  have := Plan.slot_bounds row hi
  exact .inl (same _ (by omega))

theorem Stack.call (fr : Stack d s t p i sp v n) (bound : i < d.width)
    (seen : Seen d.name d.src a (body.specialize 0)) : Call d t a i (sp+2) body := by
  have := fr.room
  exact ⟨fr.state,seen,fr.index,bound,fr.pointer,by omega⟩

theorem Stack.returned (fr : Stack d s t p i sp v 0) (ret : Return d t u a i (sp+2) body) :
    Stack d s u p i sp v (sizeOf body) := by
  have := fr.room
  exact ⟨(fr.toEffects.weaken (Nat.le_refl _) (Nat.zero_le _)).trans
    (ret.effects.weaken (by omega) (Nat.le_refl _)),ret.state,ret.pc.trans fr.pc,ret.index,
    ret.stack,fr.room,(ret.effects.stack _ (by omega) (by omega)).trans fr.parentPtr,
    (ret.effects.stack _ (by omega) (by omega)).trans fr.left⟩

private def push (s : St) : St :=
  let m := Isa.upd (Isa.upd s.mem (s.regs R.stack) (s.regs R.node)) (s.regs R.stack+1) 0
  setReg (setReg {s with mem := m} R.stack (s.regs R.stack+2)) R.node
    (m (s.regs R.node+524289))

private theorem push_run (tag : s.regs R.tag = 1 ∨ s.regs R.tag = 2)
    (st : Pending s) (pass : ¬Rejected dispatch s) :
    Run dispatch s B.specialize (push s) ∧ s.regs R.stack < 9000 := by
  have head : Run dispatch s (dispatch.drop 3) s :=
    .no (decide_eq_false (show s.regs R.tag ≠ 0 by omega))
      (.no (decide_eq_false (show s.regs R.tag ≠ 4 by omega))
      (.no (decide_eq_false (show ¬s.regs R.tag > 2 by omega)) .refl))
  by_cases full : s.regs R.stack ≥ 9000
  · exact False.elim (noReject pass head (.stop st (.yes (decide_eq_true full) .refl)))
  exact ⟨head.trans (.no (decide_eq_false full)
    (.store (.store (.assign (.assign (.jump .refl)))))),by omega⟩

private theorem push_node (s : St) (small : s.regs R.stack < 9000) :
    (push s).regs R.node = s.mem (s.regs R.node+524289) := by
  have high := show s.regs R.node + 524289 ≠ s.regs R.stack+1 by omega
  have low := show s.regs R.node + 524289 ≠ s.regs R.stack by omega
  simp only [push,setReg,ite_true,Isa.upd,ite_eq_right high,ite_eq_right low]

theorem Miss.push (c : Miss d s p i sp body) (node : s.regs R.node = p)
    (orig : Original d.src p k a b) (kind : k = 1 ∨ k = 2) (tag : s.regs R.tag = k)
    (pass : ¬Rejected dispatch s) :
    ∃ t, Run dispatch s B.specialize t ∧ Stack d s t p i sp 0 0 ∧ t.regs R.node = a := by
  obtain ⟨path,room⟩ := push_run (by rw [tag]; exact kind) c.state.pending pass
  have stack := c.stack
  have := c.range
  refine ⟨_,path,.make c.state (by omega) rfl rfl rfl rfl c.index (congrArg (· + 2) stack) ?_ ?_ ?_,?_⟩
  · exact (ite_eq_right (show sp ≠ s.regs R.stack+1 by omega)).trans ((ite_eq_left stack.symm).trans node)
  · exact ite_eq_left (congrArg (· + 1) stack.symm)
  · intro j other
    exact (ite_eq_right (show j ≠ s.regs R.stack+1 by omega)).trans (ite_eq_right (by omega))
  · rw [push_node s room,node]
    exact (c.state.read orig (by omega)).2.1

private def descendRight (s : St) : St :=
  let m := Isa.upd s.mem (s.regs R.stack-1) (s.regs R.node)
  setReg {s with mem := m} R.node (m (524290 + m (s.regs R.stack-2)))

private theorem Stack.last (fr : Stack d s t p i sp v n) :
    t.regs R.stack ≠ 6000 ∧ t.mem (t.regs R.stack-1) = v := by
  have := fr.room
  rw [fr.pointer,Nat.add_sub_assoc (by decide : 1 ≤ 2)]
  exact ⟨by omega,fr.left⟩

theorem Stack.right (fr : Stack d s t p i sp 0 n) (orig : Original d.src p k a b) (nz : k ≠ 0) :
    ∃ u, Run B.resume t B.specialize u ∧ Stack d t u p i sp (t.regs R.node) 0 ∧
      u.regs R.node = b := by
  have run : Run B.resume t B.specialize (descendRight t) :=
    .no (decide_eq_false fr.last.1) (.no (decide_eq_false (fun ne => ne fr.last.2))
      (.store (.assign (.jump .refl))))
  have := fr.room
  have ptr := fr.pointer
  refine ⟨_,run,.make fr.state fr.room rfl rfl rfl rfl fr.index ptr ?_ ?_ ?_,?_⟩
  · exact (ite_eq_right (show sp ≠ t.regs R.stack-1 by omega)).trans fr.parentPtr
  · exact ite_eq_left (by omega)
  · intro j other; exact ite_eq_right (by omega)
  · have read := (fr.state.read orig nz).2.2
    change Isa.upd _ _ _ (524290 + Isa.upd _ _ _ (t.regs R.stack-2)) = _
    rw [ptr,Nat.add_sub_cancel,Isa.upd,ite_eq_right (by omega),
      Isa.upd,ite_eq_right (by omega),fr.parentPtr,Nat.add_comm,read]

abbrev compareChildren := B.rebuild.drop 5

private def restore (s : St) : St :=
  let sp := s.regs R.stack-2
  let p := s.mem sp
  let t := setReg (setReg s R.b (s.regs R.node)) R.stack sp
  let t := setReg (setReg t R.node p) R.a (s.mem (sp+1))
  setReg t R.slot (s.mem (5000000+p) + s.regs R.n)

/-- Re-read the saved parent, not an assumed high-level return value. -/
theorem Stack.pop (fr : Stack d s t p i sp v n) (live : v ≠ 0)
    (seen : Seen d.name d.src p (body.specialize 0)) (bound : i < d.width)
    (empty : t.mem (d.slot p i) = 0) :
    ∃ u, Run B.resume t compareChildren u ∧ Miss d u p i sp body ∧
      u.regs R.node = p ∧ u.regs R.a = v ∧ u.regs R.b = t.regs R.node ∧
      u.regs R.pc = t.regs R.pc ∧ u.mem = t.mem ∧ u.regs R.out = t.regs R.out := by
  have nz : t.mem (t.regs R.stack-1) ≠ 0 := by rwa [fr.last.2]
  have run : Run B.resume t compareChildren (restore t) :=
    .no (decide_eq_false fr.last.1) (.yes (decide_eq_true nz)
      (.assign (.assign (.assign (.assign (.assign .refl))))))
  have stack : t.regs R.stack-2 = sp := by rw [fr.pointer,Nat.add_sub_cancel]
  have ptr : t.mem (t.regs R.stack-2) = p := by rw [stack,fr.parentPtr]
  have := fr.room
  refine ⟨_,run,⟨⟨fr.state.regs rfl rfl rfl rfl,seen,fr.index,bound,stack,by omega⟩,?_,empty⟩,
    ptr,?_,rfl,rfl,rfl,rfl⟩
  · change t.mem (5000000+t.mem (t.regs R.stack-2)) + t.regs R.n = _
    rw [ptr,fr.state.map seen.row,fr.index]
  · change t.mem (t.regs R.stack-2+1) = _
    rw [stack,fr.left]

end FormLang.Stage2.LogicParserGuest.Instances
