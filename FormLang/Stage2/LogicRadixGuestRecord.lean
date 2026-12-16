import FormLang.Stage2.LogicRadixGuestAllocate

/-! The five writes at `record`. The last store publishes the fresh pointer
only after its triple has been written and its own root has been cleared.
Pin down the unchanged words both relative to `allocate` (for the new
branch) and relative to `intern` (for earlier trees, old rows and callers). -/
namespace FormLang.Stage2.LogicParserGuest.Radix

structure Recorded (s w t : St) : Prop where
  regs : ∀ r, Kept r → t.regs r = s.regs r
  heap : t.regs R.heap = w.regs R.heap
  counts : Counts s t
  budget : t.regs R.n ≤ 250000
  cap : t.mem 5003 ≤ 1943216
  fresh : Fresh s (t.regs R.node)
  tag : t.mem (t.regs R.node+524288) = s.regs R.tag
  left : t.mem (t.regs R.node+524289) = s.regs R.a
  right : t.mem (t.regs R.node+524290) = s.regs R.b
  empty : t.mem (5000000+t.regs R.node) = 0
  publish : t.mem (w.regs R.slot) = t.regs R.node
  frame : ∀ j, j ≠ 5003 → (j < t.regs R.node+524288 ∨ t.regs R.node+524291 ≤ j) →
    j ≠ 5000000+t.regs R.node → j ≠ w.regs R.slot → t.mem j = w.mem j

private def emit (m : RAM) (p slot tag a b : Nat) :=
  let m := Isa.upd (Isa.upd (Isa.upd m (p+524288) tag) (p+524289) a) (p+524290) b
  Isa.upd (Isa.upd m (5000000+p) 0) slot p

private def record (s : St) : St :=
  {s with mem := emit s.mem (s.regs R.node) (s.regs R.slot) (s.regs R.tag) (s.regs R.a) (s.regs R.b)}

private theorem record_run (s : St) : Run B.record s B.result (record s) :=
  .store (.store (.store (.store (.store (.label .refl)))))

private theorem emit_frame (m : RAM) (p slot tag a b j : Nat) (outside : j < p+524288 ∨ p+524291 ≤ j)
    (ne : j ≠ 5000000+p) (ns : j ≠ slot) : emit m p slot tag a b j = m j := by
  simp only [emit,Isa.upd,ite_eq_right ne,ite_eq_right ns,
    ite_eq_right (show j ≠ p+524288 by omega),ite_eq_right (show j ≠ p+524289 by omega),
    ite_eq_right (show j ≠ p+524290 by omega)]

private theorem emit_words (m : RAM) (p slot tag a b : Nat) (hi : p+3 ≤ 1943216)
    (low : 5000000 ≤ slot) (ne : slot ≠ 5000000+p) :
    let m' := emit m p slot tag a b
    m' (p+524288) = tag ∧ m' (p+524289) = a ∧ m' (p+524290) = b ∧ m' (5000000+p) = 0 ∧
      m' slot = p ∧ m' 5003 = m 5003 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,emit_frame _ _ _ _ _ _ _ (by omega) (by omega) (by omega)⟩ <;>
    simp (disch := omega) [emit,Isa.upd,ite_eq_right]

variable {s w t u : St} {addr : Names} {f : Table} {l i c : Nat}

private theorem keep_counts (book : Reserved s w t) (lists : (record t).mem 5003 = t.mem 5003) :
    Counts s (record t) := by
  unfold Counts
  rw [lists]; exact book.counts

theorem record_ok (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (hole : Hole s w l) (book : Reserved s w t) : Recorded s w (record t) := by
  have low : 5000000 ≤ t.regs R.slot := by
    have := hole.slot.low
    have := inv.layout.heap.1
    have := hole.hole
    rw [book.slot]; omega
  have ne : t.regs R.slot ≠ 5000000+t.regs R.node := by
    rw [book.slot]; exact hole.distinct inv root book.fresh
  have hi := (book.fresh.range inv.layout).2.2
  obtain ⟨tag,a,b,empty,slot,lists⟩ := emit_words t.mem (t.regs R.node) (t.regs R.slot)
    (t.regs R.tag) (t.regs R.a) (t.regs R.b) hi low ne
  refine ⟨book.regs,book.heap,keep_counts book lists,book.budget,
    Nat.le_trans (Nat.le_of_eq lists) book.cap,book.fresh,
    tag.trans (book.regs _ (by decide)),a.trans (book.regs _ (by decide)),
    b.trans (book.regs _ (by decide)),empty,?_,?_⟩
  · rw [← book.slot]; exact slot
  · intro j other outside nr ns
    rw [← book.slot] at ns
    exact (emit_frame _ _ _ _ _ _ j outside nr ns).trans (book.frame j other)

theorem finish_run (inv : Inv addr s f) (root : Root addr s (s.regs R.a)) (hole : Hole s w l) :
    (Stopped B.allocate w ∧ ¬Affordable s) ∨ ∃ t, Run B.allocate w B.result t ∧ Recorded s w t := by
  rcases allocate_run inv hole with bad | ⟨u,path,book⟩
  · exact .inl bad
  · exact .inr ⟨_,path.trans (record_run u),record_ok inv root hole book⟩

theorem Recorded.afford (rec : Recorded s w t) : Affordable s := by
  have h := rec.counts
  by_cases eq : s.regs R.tag = 5
  · rw [Counts,ite_eq_left eq] at h
    rw [Affordable,ite_eq_left eq]
    have := rec.cap; omega
  · rw [Counts,ite_eq_right eq] at h
    rw [Affordable,ite_eq_right eq,← h.2.2.1]
    exact rec.budget

theorem Recorded.writes (rec : Recorded s w t) (hole : Hole s w l) (j : Nat) (other : j ≠ 5003)
    (outside : j < t.regs R.node+524288 ∨ t.regs R.node+524291 ≤ j)
    (nr : j ≠ 5000000+t.regs R.node) (nl : j ≠ l)
    (old : j < s.regs R.heap ∨ t.regs R.heap ≤ j) : t.mem j = s.mem j := by
  rw [rec.heap] at old
  have := hole.hole
  exact (rec.frame j other outside nr (by omega)).trans (hole.frame j nl old)

theorem Recorded.keep (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (j : Nat) (other : j ≠ 5003) (outside : j < s.regs R.out + 524288 ∨ 2467504 ≤ j ∧ j < 5000000) :
    t.mem j = s.mem j := by
  have := inv.layout.heap.1
  have := hole.slot.low
  have := rec.fresh.range inv.layout
  exact rec.writes hole j other (by omega) (by omega) (by omega) (.inl (by omega))

theorem Recorded.high (rec : Recorded s w t) (inv : Inv addr s f) (j : Nat) (lo : 5000000 ≤ j)
    (nr : j ≠ 5000000+t.regs R.node) (ns : j ≠ w.regs R.slot) : t.mem j = w.mem j := by
  have := rec.fresh.range inv.layout
  exact rec.frame j (by omega) (.inr (by omega)) nr ns

theorem Forked.splice (fork : Forked s w l i c) (inv : Inv addr s f)
    (root : Root addr s (s.regs R.a)) (rec : Recorded s w t) :
    Splice s.mem t.mem (s.regs R.heap) (s.regs R.a) (key s) l i c (t.regs R.node) := by
  have early := fork.slot.high inv root
  have lMin := fork.slot.low
  have hMin := inv.layout.heap.1
  have fresh := rec.fresh.range inv.layout
  have diff : s.regs R.a ≠ t.regs R.node := fun eq => rec.fresh.notRoot inv (eq ▸ root)
  have within := link.range (s.regs R.heap) (side (key s) c)
  have new := fork.openSlot
  refine ⟨hMin,inv.layout.heap.2.2,by omega,by omega,?_,?_,?_,?_,?_,?_⟩
  · have sl := fork.slot
    unfold Slot at sl
    exact (rec.high inv l lMin (by omega) (by omega)).trans fork.parent
  · exact (rec.high inv _ (by omega) (by omega) (by omega)).trans fork.threshold
  · exact (rec.high inv _ (by omega) (by omega) (by omega)).trans fork.bit
  · rw [← new]; exact rec.publish
  · have := link.range (s.regs R.heap) (!side (key s) c)
    have ne : link (s.regs R.heap) (!side (key s) c) ≠ w.regs R.slot := by
      rw [new]; intro eq
      exact (show ∀ d : Bool, d ≠ !d by decide) _ (link.injective _ eq.symm)
    exact (rec.high inv _ (by omega) (by omega) ne).trans fork.oldChild
  · intro j place ne
    have := root.bounds inv
    exact rec.writes fork.toHole j (by omega) (.inr (by omega)) (by omega) ne (.inl (by omega))

end FormLang.Stage2.LogicParserGuest.Radix
