import FormLang.Stage2.TermInternerGuestLink
import FormLang.Stage2.TermGuestCuts

/-!
# Returning paths of the term guest interner

A hit and an allocation share the last conditional store at `found`. An
allocation reads its children's free indices from the *post-link* memory,
including the optional initialization of the next variable slot. Even on
aliased or uninitialized inputs these are the exact named-program effects.
-/
namespace FormLang.Stage2.TermGuest.Interner
open TermMemo (World addr)
open TermHeap (bucketOf variableSlot put3 linked freeWord allocate_cursors)

variable {s : St} {w : World}

def cached (s : St) : St :=
  {s with mem := variableSlot s.mem (s.regs R.slots) (inputs s) (s.regs R.node)}

/-- The variable must be in range *after* any increment at `link_node`. -/
theorem found_result (s : St) : Run B.found s B.result (cached s) := by
  unfold cached variableSlot inputs
  dsimp only
  by_cases other : s.regs R.tag ≠ 1
  · rw [ite_eq_left other]
    exact .yes (decide_eq_true other) .refl
  rw [ite_eq_right other]
  refine .no (decide_eq_false other) ?_
  split
  · rename_i far
    exact .yes (decide_eq_true far) .refl
  · rename_i near
    exact .no (decide_eq_false near) (.store (.jump .refl))

theorem found_loaded (loaded : Loaded s w) :
    Loaded (cached s) (TermHeap.found w (inputs s) (s.regs R.node)) := by
  refine ⟨?_, loaded.heap, loaded.slots⟩
  unfold cached
  rw [loaded.mem, loaded.slots]
  rfl

private theorem maximum (s : St) (q : Nat) :
    Run B.max_index (setReg s R.q q) B.free_index
      (setReg s R.q (if q ≥ s.mem (s.regs R.a+5) then q else s.mem (s.regs R.a+5))) := by
  split
  · rename_i ge
    exact .yes (decide_eq_true ge) .refl
  · rename_i lt
    refine .no (decide_eq_false lt) (.assign (.label ?_))
    rw [overwrite]; exact .refl

/-- The `tag = 4` case takes the unadjusted maximum. For the two binders
we use the guest's saturating subtraction, including right index zero. -/
theorem free_start (s : St) (op : s.regs R.op ≠ 9) :
    Run B.free_start s B.free_index (setReg s R.q (freeWord s.mem (inputs s))) := by
  unfold freeWord inputs
  dsimp only
  refine .no (decide_eq_false op) (.assign ?_)
  by_cases sort : s.regs R.tag = 0
  · rw [ite_eq_left sort]
    exact .yes (decide_eq_true sort) .refl
  rw [ite_eq_right sort]
  refine .no (decide_eq_false sort) (.assign ?_)
  rw [overwrite]
  by_cases var : s.regs R.tag = 1
  · rw [ite_eq_left var]
    exact .yes (decide_eq_true var) .refl
  rw [ite_eq_right var]
  refine .no (decide_eq_false var) (.assign ?_)
  rw [overwrite]
  by_cases app : s.regs R.tag = 4
  · rw [ite_eq_left app]
    exact .yes (decide_eq_true app) (maximum s (s.mem (s.regs R.b+5)))
  · rw [ite_eq_right app]
    refine .no (decide_eq_false app) (.assign (.label ?_))
    rw [overwrite]
    exact maximum s (s.mem (s.regs R.b+5)-1)

private def finalized (s : St) : St :=
  let q := freeWord s.mem (inputs s)
  cached (store (setReg s R.q q) (s.regs R.node+5) q)

private theorem finalize (s : St) (op : s.regs R.op ≠ 9) :
    Run B.free_start s B.result (finalized s) :=
  (free_start s op).trans (.store (.label (found_result _)))

/-- Complete register frame, including both scratch registers: the head
address in `p` survives, while `q` now holds the new free index. -/
structure Built (s t : St) (w : World) : Prop where
  loaded : Loaded t (TermHeap.allocate w (inputs s))
  node : t.regs R.node = addr w.len
  q : t.regs R.q = freeWord (linked w (inputs s)).1 (inputs s)
  frame : ∀ r : Fin 21, r ≠ R.node → r ≠ R.heap → r ≠ R.q → r ≠ R.slots →
    t.regs r = s.regs r

/-- The check is on the address of the next row, not on its last word. -/
theorem allocate_result (loaded : Loaded s w) (head : s.regs R.p = bucketOf (inputs s))
    (op : s.regs R.op ≠ 9) (space : addr w.len < 16600000) :
    ∃ t, Run B.allocate s B.result t ∧ Built s t w := by
  let n := s.regs R.heap
  let u := {setReg (setReg s R.node n) R.heap (n+6) with mem := put3 s.mem n (inputs s)}
  have room : ¬s.regs R.heap ≥ 16600000 := by rw [loaded.heap]; exact Nat.not_le_of_gt space
  have init : Run B.allocate s B.link_node u :=
    .no (decide_eq_false room) (.assign (.assign (.store (.store (.store (.label .refl))))))
  obtain ⟨v, link, mem, slots, frame⟩ := link_node (s := u) (i := w.len) loaded.heap
  have op' : v.regs R.op ≠ 9 := by rw [frame R.op (by decide) (by decide)]; exact op
  have bucket : TermCompact.install u.mem w.len (u.regs R.p) (u.regs R.slots) =
      linked w (inputs s) := by
    change TermCompact.install (put3 s.mem (s.regs R.heap) (inputs s)) w.len
      (s.regs R.p) (s.regs R.slots) = _
    rw [loaded.mem, loaded.heap, head, loaded.slots]; rfl
  rw [bucket] at mem slots
  have tr : inputs v = inputs s := by
    unfold inputs
    rw [frame R.tag (by decide) (by decide), frame R.a (by decide) (by decide),
      frame R.b (by decide) (by decide)]
    rfl
  have node : v.regs R.node = addr w.len := (frame _ (by decide) (by decide)).trans loaded.heap
  refine ⟨finalized v, init.trans (link.trans (finalize v op')), ⟨⟨?_, ?_, ?_⟩, node, ?_, ?_⟩⟩
  · change variableSlot (Isa.upd v.mem (v.regs R.node+5) (freeWord v.mem (inputs v)))
      (v.regs R.slots) (inputs v) (v.regs R.node) = _
    rw [mem, slots, tr, node]; rfl
  · change v.regs R.heap = _
    rw [frame _ (by decide) (by decide), (allocate_cursors _ _).1]
    exact congrArg (·+6) loaded.heap
  · exact slots.trans (allocate_cursors _ _).2
  · change freeWord v.mem (inputs v) = _
    rw [mem, tr]
  · intro r hn hh hq hs
    change (if r = R.q then freeWord v.mem (inputs v) else v.regs r) = _
    rw [ite_eq_right hq, frame r hq hs]
    simp only [u, setReg, ite_eq_right hh, ite_eq_right hn]

end FormLang.Stage2.TermGuest.Interner
