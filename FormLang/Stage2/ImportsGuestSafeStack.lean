import FormLang.Stage2.ImportsGuestSafeHeap

/-!
# Physical resolver stack and the DFS measure

Each readable suffix reserves one extra character for a final row without
an explicit line ending. Each suspended suffix also reserves one pop. The
`import` prefix pays for both reservations when a file is pushed. Thus the
same measure decreases on every return to `next_line`, even when a file
ends exactly at an import, and bounds all three growing arenas.
-/
namespace FormLang.Stage2.ImportsGuest.Safety

def due (p e : Nat) := e - p + if p < e then 1 else 0

def credit (xs : Tickets) (k e p : Nat) := weight xs + k + due p e

/-- Frames strictly below `sp` contain a node and a validated return cursor. -/
inductive Stack (m : Ram) (lim h : Nat) : Nat → Nat → Prop where
  | root : Stack m lim h 5002 0
  | push {sp k r e} (prev : Stack m lim h sp k) (node : Node h (m sp))
      (saved : m (sp+1) = r) (text : Text m r e lim) :
      Stack m lim h (sp+2) (k + due r e + 1)

structure Active (xs : Tickets) (k e p lim h sp : Nat) (m : Ram) : Prop where
  db : Heap false lim h m xs
  stack : Stack m lim h sp k
  node : Node h (m sp)
  top : sp ≤ 5128
  text : Text m p e lim

abbrev Live (xs : Tickets) (k e p : Nat) (s : St) :=
  Active xs k e p (s.regs R.limit) (s.regs R.heap) (s.regs R.sp) s.mem

structure Budget (h out req n : Nat) : Prop where
  low : 1048576 ≤ out
  high : out + n ≤ 1835009
  base : 1850000 ≤ req
  bound : req + n ≤ 2636433
  cap : h + 5 * n ≤ 15285765

abbrev Room (s : St) (n : Nat) := Budget (s.regs R.heap) (s.regs R.out) (s.regs R.requests) n

abbrev Next (fuel : Nat) := ∀ {xs k e s}, Live xs k e (s.regs R.p) s →
  Room s (credit xs k e (s.regs R.p)) → credit xs k e (s.regs R.p) < fuel → Guard B.next_line s

variable {m n : Ram} {lim h g sp k p q e i v out req x y : Nat} {xs : Tickets}

theorem Budget.cut (a : Budget h out req x) (le : y ≤ x) : Budget h out req y := by
  obtain ⟨l,u,b,c,d⟩ := a
  exact ⟨l,by omega,b,by omega,by omega⟩

theorem Stack.bounds (a : Stack m lim h sp k) : 5002 ≤ sp ∧ sp % 2 = 0 := by
  induction a with
  | root => decide
  | push _ _ _ _ ih => omega

theorem Stack.frame (a : Stack m lim h sp k) (grow : h ≤ g) (read : Reads m n)
    (same : ∀ j, 5000 < j → j < sp → n j = m j) : Stack n lim g sp k := by
  induction a with
  | root => exact .root
  | @push sp k r e prev node saved text ih =>
    have := prev.bounds.1
    exact .push (ih fun j lo hi => same j lo (by omega))
      (by rw [same sp (by omega) (by omega)]; exact node.grow grow)
      ((same (sp+1) (by omega) (by omega)).trans saved) (text.frame read)

theorem Stack.pop (a : Stack m lim h sp k) (ne : sp ≠ 5002) :
    ∃ b r e, Stack m lim h (sp-2) b ∧ Node h (m (sp-2)) ∧ m (sp-2+1) = r ∧
      Text m r e lim ∧ k = b + due r e + 1 := by
  cases a with
  | root => contradiction
  | push prev node saved text => exact ⟨_,_,_,prev,node,saved,text,rfl⟩

theorem Active.frame (a : Active xs k e p lim h sp m) (db : Heap false lim g n xs)
    (grow : h ≤ g) (read : Reads m n) (same : ∀ j, 5000 < j → j ≤ sp → n j = m j) :
    Active xs k e p lim g sp n := by
  have := a.stack.bounds.1
  refine ⟨db,a.stack.frame grow read (fun j lo hi => same j lo (Nat.le_of_lt hi)),?_,a.top,
    a.text.frame read⟩
  rw [same _ (by omega) (Nat.le_refl _)]
  exact a.node.grow grow

theorem Active.suffix (a : Active xs k e p lim h sp m) (lo : p ≤ q) (hi : q ≤ e) :
    Active xs k e q lim h sp m :=
  ⟨a.db,a.stack,a.node,a.top,a.text.suffix lo hi⟩

/-- The stack, output and request arenas are disjoint from the input and trie. -/
def Scratch (i : Nat) := 5000 < i ∧ i < 524288 ∨ 917504 ≤ i ∧ i < 2700000

theorem Scratch.read (ok : Scratch i) : Reads m (Isa.upd m i v) := by
  intro j hj; unfold InputCell at hj; unfold Scratch at ok
  exact ite_eq_right (show j ≠ i by omega)

theorem Heap.write {b : Bool} (db : Heap b lim h m xs) (ok : Scratch i) :
    Heap b lim h (Isa.upd m i v) xs := by
  refine db.frame ?_ ok.read
  intro j hj; unfold Scratch at ok
  exact ite_eq_right (show j ≠ i by omega)

theorem Active.write (a : Active xs k e p lim h sp m) (ok : Scratch i) (lt : sp < i) :
    Active xs k e p lim h sp (Isa.upd m i v) := by
  refine a.frame (a.db.write ok) (Nat.le_refl _) ok.read ?_
  intro j _ hi; exact ite_eq_right (show j ≠ i by omega)

theorem Active.mark (a : Active xs k e p lim h sp m) (node : Node h i) :
    Active xs k e p lim h sp (Isa.upd m (i+4) 2) := by
  have := a.top; have := node.1
  refine a.frame (a.db.mark node (.inr rfl) (fun _ _ _ mem => mem)) (Nat.le_refl _) ?_ ?_
  · intro j hj; unfold InputCell at hj
    exact ite_eq_right (show j ≠ i+4 by omega)
  · intro j _ hi; exact ite_eq_right (show j ≠ i+4 by omega)

end FormLang.Stage2.ImportsGuest.Safety
