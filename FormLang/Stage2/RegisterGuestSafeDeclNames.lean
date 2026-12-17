import FormLang.Stage2.RegisterGuestSafetyCuts

/-!
# Safety of the two declaration lists

A nonzero aligned tag is before the terminator. A tag passing the guest's
pointer test also names a complete trie node. The binding writes touch only
its fourth word, so they preserve the tape, vector keyword and label fields.
The two loops increment different counters on opposite sides of the write.
-/
namespace FormLang.Stage2.RegisterGuest.Safety.Decl

structure Frame (heap stop p : Nat) (m : Nat → Nat) : Prop where
  tape : TapeBounds heap stop m
  lo : 1500012 ≤ p
  hi : p ≤ stop
  align : p % 3 = 0
  vectors : m 1500009 ≠ 0

variable {heap stop p a v : Nat} {m : Nat → Nat} {s : St}

theorem Frame.bound (h : Frame heap stop p m) : p < 2000000 :=
  Nat.lt_of_le_of_lt h.hi h.tape.stop_hi

theorem Frame.step (h : Frame heap stop p m) (nz : m p ≠ 0) : Frame heap stop (p+3) m := by
  have ne : p ≠ stop := fun eq => nz (eq ▸ h.tape.zero)
  have := h.hi
  have := h.align
  have := h.tape.align
  exact ⟨h.tape,Nat.le_trans h.lo (Nat.le_add_right _ _),by omega,by omega,h.vectors⟩

private theorem Frame.bind (h : Frame heap stop p m) (node : Node heap a) :
    Frame heap stop p (Isa.upd m (a+3) v) := by
  have := node.1
  refine ⟨h.tape.bind node,h.lo,h.hi,h.align,?_⟩
  rw [Isa.upd,ite_eq_right (by omega)]
  exact h.vectors

theorem Frame.body (h : Frame heap stop (s.regs R.p) s.mem) (count : s.regs R.count ≤ 26)
    (pc : s.regs R.pc = 10000) (cursor : s.regs R.cursor = 1048576) : BodyStart heap stop s := by
  refine ⟨h.tape,?_,h.lo,h.hi,h.align,by omega,by omega,by omega,by omega,by omega,count⟩
  intro i lo hi
  omega

/-- Common read and guard sequence. Only the continuing path through the
actual capacity check needs a bounded increment. -/
private theorem names {l : Label} {r : Fin 23} {cap : Fin (2^64)} {q : Cursor}
    (h : Frame heap stop (s.regs R.p) s.mem)
    (done : s.mem (s.regs R.p) = 10 → Guard l.cursor (setReg s R.name (s.mem (s.regs R.p))))
    (take : ∀ a, Node heap a → Frame heap stop (s.regs R.p+3) s.mem →
      (setReg s R.name a).regs r < cap.val → Guard q (setReg s R.name a)) :
    Guard (.scalar (.assign R.name (.load (.reg R.p))) ::
      .branch ⟨.reg R.name, .eq, .lit 10⟩ l.bytes ::
      .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
      .branch ⟨.reg R.name, .eq, .load (.lit 1500000)⟩ Label.halt.bytes ::
      .branch ⟨.reg R.name, .eq, .load (.lit 1500003)⟩ Label.halt.bytes ::
      .branch ⟨.reg R.name, .eq, .load (.lit 1500006)⟩ Label.halt.bytes ::
      .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
      .branch ⟨.reg r, .ge, .lit cap⟩ Label.halt.bytes :: q) s := by
  have := h.bound
  refine .assign (by reg_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
  · intro hit
    exact done (of_decide_eq_true hit)
  intro _
  refine .check ⟨trivial,trivial⟩ ?_
  intro high
  have tag : 2000000 ≤ s.mem (s.regs R.p) := Nat.le_of_not_gt (of_decide_eq_false high)
  have moved := h.step (by omega)
  have room := moved.hi
  have node := h.tape.tags _ h.lo (by omega) h.align tag
  have := node.2.1
  have := h.tape.heap_hi
  iterate 4 refine .skip (by reg_bounds) ?_
  exact .check ⟨trivial,trivial⟩ fun ok => take _ node moved (Nat.lt_of_not_ge (of_decide_eq_false ok))

theorem registerList (h : Frame heap stop (s.regs R.p) s.mem) (count : s.regs R.count ≤ 26)
    (finish : ∀ {t : St}, Frame heap stop (t.regs R.p) t.mem → t.regs R.count ≤ 26 →
      t.mem (t.regs R.p) = 10 → Guard B.program t) : Guard B.register_list s := by
  induction fuel : 26 - s.regs R.count using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine names h (fun line => finish h count line) ?_
    intro a node moved room
    change s.regs R.count < 26 at room
    have := node.2.1
    have := h.tape.heap_hi
    have := h.bound
    refine .assign (by reg_bounds) (.store (by reg_bounds) (.assign (by reg_bounds) (.jump ?_)))
    exact ih (26 - (s.regs R.count+1)) (by omega) (moved.bind node) room rfl

theorem vectorList (h : Frame heap stop (s.regs R.p) s.mem) (count : s.regs R.count ≤ 26)
    (pc : s.regs R.pc = 10000) (cursor : s.regs R.cursor = 1048576) (target : s.regs R.target ≤ 16)
    (finish : ∀ {t : St}, BodyStart heap stop t → t.regs R.target ≤ 16 → Guard B.vector_init t) :
    Guard B.vector_list s := by
  induction fuel : 16 - s.regs R.target using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine names h (fun _ => finish (Frame.body h count pc cursor) target) ?_
    intro a node moved room
    change s.regs R.target < 16 at room
    have := node.2.1
    have := h.tape.heap_hi
    have := h.bound
    refine .store (by reg_bounds) (.assign (by reg_bounds) (.assign (by reg_bounds) (.jump ?_)))
    exact ih (16 - (s.regs R.target+1)) (by omega) (moved.bind node) count pc cursor room rfl

end FormLang.Stage2.RegisterGuest.Safety.Decl
