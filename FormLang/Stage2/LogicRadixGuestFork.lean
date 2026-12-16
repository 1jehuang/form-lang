import FormLang.Stage2.LogicRadixGuestLookup

/-! A reached `fork` either fails the branch-arena check or initializes
three words of the fresh branch and redirects exactly one old link. The
fourth word is the incoming slot for `record` and may still be dirty. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

def Stopped (p : Cursor) (s : St) : Prop :=
  ∃ t, Run p s B.halt t ∧ t.mem 524286 ≠ 0 ∧ t.mem 524287 = 0

/-- Combined vacant-root and freshly forked paths into `allocate`. -/
structure Hole (s w : St) (l : Nat) : Prop where
  regs : ∀ r, Kept r → w.regs r = s.regs r
  out : w.regs R.out = s.regs R.out
  n : w.regs R.n = s.regs R.n
  slot : Slot (s.regs R.heap) (s.regs R.a) l
  heap : w.regs R.heap = s.regs R.heap ∨ w.regs R.heap = s.regs R.heap + 4
  bound : w.regs R.heap ≤ 11600000
  hole : w.regs R.slot = l ∨ s.regs R.heap ≤ w.regs R.slot ∧ w.regs R.slot < w.regs R.heap
  frame : ∀ j, j ≠ l → (j < s.regs R.heap ∨ w.regs R.heap ≤ j) → w.mem j = s.mem j

structure Forked (s w : St) (l i c : Nat) : Prop extends Hole s w l where
  bump : w.regs R.heap = s.regs R.heap + 4
  openSlot : w.regs R.slot = link (s.regs R.heap) (side (key s) c)
  parent : w.mem l = s.regs R.heap
  threshold : w.mem (s.regs R.heap) = c
  bit : w.mem (s.regs R.heap+1) = 5010+i
  oldChild : w.mem (link (s.regs R.heap) (!side (key s) c)) = s.mem l

variable {s t w : St} {addr : Names} {f : Table} {l i c : Nat}

theorem Stopped.before {p q : Cursor} (fail : Stopped q t) (head : Run p s q t) : Stopped p s := by
  obtain ⟨u,tail,fail⟩ := fail
  exact ⟨u,head.trans tail,fail⟩

theorem Hole.empty (inv : Inv addr s f) (keep : Intact s w) (slot : w.regs R.slot = rootWord s) :
    Hole s w (rootWord s) := by
  refine ⟨keep.regs,keep.out,keep.n,.inl rfl,.inl keep.heap,?_,.inl slot,fun i _ _ => ?_⟩
  · rw [keep.heap]; exact inv.layout.heap.2.1
  · rw [keep.mem]

theorem Slot.low {h a : Nat} (sl : Slot h a l) : 5000000 ≤ l := by unfold Slot at sl; omega

theorem Slot.high (sl : Slot (s.regs R.heap) (s.regs R.a) l) (inv : Inv addr s f)
    (root : Root addr s (s.regs R.a)) : l < s.regs R.heap := by
  have := inv.layout.heap.1
  have := root.bounds inv
  unfold Slot at sl; omega

theorem Hole.low (u : Hole s w l) (inv : Inv addr s f) {j : Nat} (lt : j < 5000000) :
    w.mem j = s.mem j := by
  have := inv.layout.heap.1
  have := u.slot.low
  exact u.frame _ (by omega) (.inl (by omega))

private def grow (s : St) (d : Bool) :=
  let h := s.regs R.heap
  let w := store (store (store s (s.regs R.slot) h) h (s.regs R.name)) (h+1) (s.regs R.bit)
  let w := setReg w R.slot (h+2)
  let w := store w (link h (!d)) (s.regs R.node)
  let w := if d then setReg w R.slot (h+3) else w
  setReg w R.heap (h+4)

private theorem grow_run (room : s.regs R.heap < 11600000) :
    Run B.fork s B.allocate (grow s (side (s.regs R.key) (s.regs R.name))) := by
  cases eq : side (s.regs R.key) (s.regs R.name)
  · exact .no (decide_eq_false (Nat.not_le.mpr room)) (.store (.store (.store (.assign
      (.yes (decide_eq_true (side_left.mp eq)) (.store (.label (.assign (.label .refl)))))))))
  · exact .no (decide_eq_false (Nat.not_le.mpr room)) (.store (.store (.store (.assign
      (.no (decide_eq_false (Nat.not_lt.mpr (side_right.mp eq)))
        (.store (.assign (.jump (.assign (.label .refl))))))))))

private def plant (m : RAM) (h l c b v : Nat) (d : Bool) :=
  Isa.upd (Isa.upd (Isa.upd (Isa.upd m l h) h c) (h+1) b) (link h (!d)) v

private theorem grow_regs (s : St) (d : Bool) :
    (∀ r, Kept r → (grow s d).regs r = s.regs r) ∧
    (grow s d).regs R.slot = link (s.regs R.heap) d ∧
    (grow s d).regs R.heap = s.regs R.heap + 4 ∧
    (grow s d).regs R.out = s.regs R.out ∧ (grow s d).regs R.n = s.regs R.n ∧
    (grow s d).mem = plant s.mem (s.regs R.heap) (s.regs R.slot) (s.regs R.name)
      (s.regs R.bit) (s.regs R.node) d := by
  cases d <;> refine ⟨?_,rfl,rfl,rfl,rfl,rfl⟩ <;> intro r keep <;>
    simp only [grow,setReg,store,Bool.false_eq_true,↓reduceIte,
      ite_eq_right keep.2.2.2.2.2.1,ite_eq_right keep.2.2.2.2.2.2.2.1]

private theorem plant_ok (m : RAM) (h l c b v : Nat) (d : Bool) (early : l < h) :
    let m' := plant m h l c b v d
    m' l = h ∧ m' h = c ∧ m' (h+1) = b ∧ m' (link h (!d)) = v ∧
    ∀ j, j ≠ l → (j < h ∨ h+4 ≤ j) → m' j = m j := by
  have := link.range h (!d)
  dsimp only
  refine ⟨?_,?_,?_,?_,fun j ne outside => ?_⟩ <;>
    simp (disch := omega) [plant,Isa.upd,ite_eq_right]

private theorem plant_run (inv : Inv addr s f) (sl : Slot (s.regs R.heap) (s.regs R.a) l)
    (early : l < s.regs R.heap) (fork : ForkAt s t l i c) (room : t.regs R.heap < 11600000) :
    ∃ w, Run B.fork t B.allocate w ∧ Forked s w l i c := by
  have path := grow_run room
  rw [fork.input,fork.name] at path
  obtain ⟨regs,slot,heap,out,n,mem⟩ := grow_regs t (side (key s) c)
  rw [fork.heap] at slot
  rw [fork.heap] at heap room
  rw [fork.mem,fork.heap,fork.slot,fork.name,fork.bit,fork.node] at mem
  obtain ⟨parent,threshold,bit,old,frame⟩ := plant_ok s.mem _ _ c (5010+i) (s.mem l)
    (side (key s) c) early
  have := inv.layout.heap.2.2
  have := link.range (s.regs R.heap) (side (key s) c)
  refine ⟨_,path,⟨fun r ok => (regs r ok).trans (fork.regs r ok),out.trans fork.out,
    n.trans fork.n,sl,.inr heap,by omega,.inr (by omega),?_⟩,heap,slot,?_,?_,?_,?_⟩
  · rw [mem,heap]; exact frame
  · rw [mem]; exact parent
  · rw [mem]; exact threshold
  · rw [mem]; exact bit
  · rw [mem]; exact old

theorem fork_run (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (sl : Slot (s.regs R.heap) (s.regs R.a) l) (fork : ForkAt s t l i c) :
    (Stopped B.fork t ∧ 11600000 ≤ s.regs R.heap) ∨
      ∃ w, Run B.fork t B.allocate w ∧ Forked s w l i c := by
  by_cases room : t.regs R.heap < 11600000
  · exact .inr (plant_run inv sl (sl.high inv root) fork room)
  · refine .inl ⟨⟨t,.yes (decide_eq_true (Nat.le_of_not_gt room)) .refl,?_⟩,
      by rw [← fork.heap]; exact Nat.le_of_not_gt room⟩
    rw [fork.mem,inv.pending.1]; exact ⟨by decide,inv.pending.2⟩

end FormLang.Stage2.LogicParserGuest.Radix
