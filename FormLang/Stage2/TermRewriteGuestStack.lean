import FormLang.Stage2.TermRewriteGuestStep

/-!
# The three result continuations of a memo miss

The tag is loaded after decrementing `k`. All other loads use the actual
returned memory as well, including those interspersed with the five writes
in `remember`. None of these transitions spends a unit of guest fuel.
-/
namespace FormLang.Stage2.TermGuest.Rewrite
open TermMemo hiding Run Saved

variable {s t v : St} {p q r : Cursor} {k l c e a b : Nat} {w : World}

theorem Edge.top (h : Edge p s q t k c) : t.regs R.k = k := h.saved.k

theorem Edge.op (h : Edge p s q t k c) : t.regs R.op = s.regs R.op := h.saved.op

theorem Edge.globals (h : Edge p s q t k c) : t.regs R.globals = s.regs R.globals :=
  h.saved.globals

theorem Edge.restore (h : Edge p s q t (s.regs R.k) c) : CallSaved s t :=
  ⟨⟨h.saved.pc,h.saved.stop,h.saved.sp,h.saved.floor,h.saved.ctx,h.globals,h.top⟩,
    h.op,h.saved.arg⟩

theorem Edge.trans (h : Edge p s q t k c) (next : Edge q t r v l e) :
    Edge p s r v l (c+e) := by
  refine ⟨h.path.trans next.path, ⟨⟨next.saved.pc.trans h.saved.pc,
    next.saved.stop.trans h.saved.stop, next.saved.sp.trans h.saved.sp,
    next.saved.floor.trans h.saved.floor, next.saved.ctx.trans h.saved.ctx,
    next.globals.trans h.globals, next.top⟩, next.op.trans h.op,
    next.saved.arg.trans h.saved.arg⟩, ?_⟩
  rw [Nat.add_comm c, ← Nat.add_assoc, next.fuel, h.fuel]

private def popped (s : St) :=
  setReg (setReg s R.k (s.regs R.k-1)) R.p (dispatch s.mem (s.regs R.k))

private theorem pop (s : St) (hi : 5 ≤ dispatch s.mem (s.regs R.k)) :
    Run B.result s (B.result.drop 6) (popped s) := by
  have skip (i : Nat) (lt : i < 5) : decide (dispatch s.mem (s.regs R.k) = i) = false :=
    decide_eq_false (by omega)
  exact .assign (.assign (.no (skip 1 (by decide)) (.no (skip 2 (by decide))
    (.no (skip 3 (by decide)) (.no (skip 4 (by decide)) .refl)))))

private theorem left (t : St) (tag : dispatch t.mem (t.regs R.k) = 5) :
    ∃ v : St, Edge B.result t B.rewrite v (rightTop (t.regs R.k)) 0 ∧
      v.mem = leftDone t.mem (t.regs R.k) (t.regs R.node) ∧
      v.regs R.heap = t.regs R.heap ∧ v.regs R.slots = t.regs R.slots ∧
      Arguments v (.rewrite (resumeRight t.mem (t.regs R.k))) := by
  let k := t.regs R.k-1
  let a := setReg (setReg (popped t) R.p (t.mem (k-4))) R.sub (t.mem (k-3))
  let u := setReg (setReg a R.cut (t.mem (k-2))) R.lift (t.mem (k-1))
  have start : Run B.result t (B.left_done.drop 4) u :=
    (pop t (by omega)).trans (.yes (decide_eq_true tag)
      (.assign (.assign (.assign (.assign .refl)))))
  by_cases app : t.mem (k-5) = 4
  · refine ⟨_, ⟨start.trans (.yes (decide_eq_true app)
      (.store (.assign (.store (.assign (.jump .refl)))))),
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
    exact (ite_eq_left app).symm
  · refine ⟨_, ⟨start.trans (.no (decide_eq_false app) (.assign (.label
      (.store (.assign (.store (.assign (.jump .refl)))))))),
      ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
    exact (ite_eq_right app).symm

/-- Recover the right child request, incrementing `cut` except at applications. -/
theorem Edge.onLeft (h : Edge p s B.result t (k+12) c) (loaded : Loaded t w)
    (node : t.regs R.node = a) (tag : dispatch w.mem (k+12) = 5) :
    ∃ v, Visit p s (advance w k a) (.rewrite (resumeRight w.mem (k+12))) v (k+9) c := by
  obtain ⟨v,flow,mem,heap,slots,args⟩ := left t (by rw [h.top,loaded.mem,tag])
  rw [h.top,(tops k).1] at flow
  rw [h.top,node,loaded.mem] at mem
  rw [h.top,loaded.mem] at args
  exact ⟨v,h.trans flow,⟨mem,heap.trans loaded.heap,slots.trans loaded.slots⟩,args⟩

private theorem right (t : St) (tag : dispatch t.mem (t.regs R.k) = 6) :
    ∃ v : St, Edge B.result t B.intern v (internTop (t.regs R.k)) 0 ∧
      v.mem = t.mem ∧ v.regs R.heap = t.regs R.heap ∧ v.regs R.slots = t.regs R.slots ∧
      Arguments v (.intern (rightDone t.mem (t.regs R.k) (t.regs R.node))) := by
  have skip : decide (dispatch t.mem (t.regs R.k) = 5) = false := decide_eq_false (by omega)
  exact ⟨_, ⟨(pop t (by omega)).trans (.no skip (.yes (decide_eq_true tag)
    (.assign (.assign (.assign (.assign (.jump .refl))))))),
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- The tag and the first argument are reloaded, the second is `node`. -/
theorem Edge.onRight (h : Edge p s B.result t (k+9) c) (loaded : Loaded t w)
    (node : t.regs R.node = b) (tag : dispatch w.mem (k+9) = 6) :
    ∃ v, Visit p s w (.intern (rightDone w.mem (k+9) b)) v (k+6) c := by
  obtain ⟨v,flow,mem,heap,slots,args⟩ := right t (by rw [h.top,loaded.mem,tag])
  rw [h.top,(tops k).2.1] at flow
  rw [h.top,node,loaded.mem] at args
  exact ⟨v,h.trans flow,⟨mem.trans loaded.mem,heap.trans loaded.heap,slots.trans loaded.slots⟩,
    args⟩

private theorem publish (t : St) (tag : dispatch t.mem (t.regs R.k) = 7) :
    ∃ v : St, Edge B.result t B.result v (memoTop (t.regs R.k)) 0 ∧
      v.mem = remember t.mem (t.regs R.k) (t.regs R.node) ∧
      v.regs R.heap = t.regs R.heap ∧ v.regs R.slots = t.regs R.slots ∧
      v.regs R.node = t.regs R.node := by
  have skip (i : Nat) (lt : i < 7) : decide (dispatch t.mem (t.regs R.k) = i) = false :=
    decide_eq_false (by omega)
  have start : Run B.result t B.remember (popped t) :=
    (pop t (by omega)).trans (.no (skip 5 (by decide)) (.no (skip 6 (by decide))
      (.yes (decide_eq_true tag) .refl)))
  let k := memoTop (t.regs R.k)
  let endRegs := setReg (setReg (popped t) R.k k) R.p (t.mem (k+4))
  have stores : Run B.remember (popped t) (B.remember.drop 2) endRegs := .assign (.assign .refl)
  let v := {endRegs with mem := remember t.mem (t.regs R.k) (t.regs R.node)}
  exact ⟨v, ⟨(start.trans stores).trans (.store (.store (.store (.store (.store (.jump .refl)))))),
    ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩,rfl⟩,rfl,rfl,rfl,rfl⟩

/-- Re-enter `result` with the original top and all five stores performed. -/
theorem Edge.onJoin (h : Edge p s B.result t (k+6) c) (loaded : Loaded t w)
    (node : t.regs R.node = a) (tag : dispatch w.mem (k+6) = 7) :
    ∃ v, Edge p s B.result v k c ∧ Loaded v (finish w k a) ∧ v.regs R.node = a := by
  obtain ⟨v,flow,mem,heap,slots,same⟩ := publish t (by rw [h.top,loaded.mem,tag])
  rw [h.top,(tops k).2.2] at flow
  rw [h.top,node,loaded.mem] at mem
  exact ⟨v,h.trans flow,⟨mem,heap.trans loaded.heap,slots.trans loaded.slots⟩,same.trans node⟩

end FormLang.Stage2.TermGuest.Rewrite
