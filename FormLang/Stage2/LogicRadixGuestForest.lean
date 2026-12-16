import FormLang.Stage2.LogicRadixGuestExtend

/-! Reattach a modified tree to the entire forest. Roots not targeted by
this call can share neither the incoming link nor an interior branch being
changed. The new row starts a completely empty tree, even if the old RAM
at its root contained something resembling a valid pointer. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

abbrev Trees (addr : Names) (s : St) (f : Table) (owner : RAM) :=
  ∀ a, Root addr s a → (s.mem (5000000+a) = 0 ∧ ∀ k, f a k = 0) ∨
    Tree s.mem owner (s.regs R.heap) a (f a) 24 0 (s.mem (5000000+a))

abbrev Target (s : St) (owner : RAM) (l : Nat) :=
  Below s.mem owner (s.regs R.heap) (s.regs R.a) 24 0 (rootWord s) l

abbrev Rebuilt (s t : St) (f : Table) (owner : RAM) :=
  Tree t.mem (Isa.upd owner (s.regs R.heap) (s.regs R.a)) (t.regs R.heap) (s.regs R.a)
    (Isa.upd (f (s.regs R.a)) (key s) (t.regs R.node)) 24 0 (t.mem (rootWord s))

variable {s w t : St} {addr : Names} {f : Table} {owner : RAM} {l p j a i c : Nat}

theorem key_band (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216) : band 24 0 (key s) := by
  unfold band key; omega

theorem Outside.root (inv : Inv addr s f) (root : Root addr s (s.regs R.a)) (owner : RAM) :
    Outside s.mem owner (s.regs R.heap) (s.regs R.a) 24 0 (rootWord s) := by
  refine ⟨.inl rfl,fun p b => .inl ?_⟩
  have := root.bounds inv
  have := b.start
  unfold rootWord; omega

private theorem Target.apart (target : Target s owner l) (inv : Inv addr s f)
    (root : Root addr s (s.regs R.a)) (ne : a ≠ s.regs R.a)
    (bi : Inside s.mem owner (s.regs R.heap) a 24 0 p) : l < p ∨ p+4 ≤ l := by
  rcases target with rfl | ⟨q,d,other,rfl⟩
  · have := root.bounds inv
    have := bi.start
    unfold rootWord; omega
  · have diff : p ≠ q := by
      intro eq; subst q; exact ne (bi.root.symm.trans other.root)
    have := bi.apart other diff
    have := link.range q d
    omega

private theorem Recorded.other (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (root : Root addr s (s.regs R.a)) (target : Target s owner l) (ne : a ≠ s.regs R.a)
    (tree : Tree s.mem owner (s.regs R.heap) a (f a) 24 0 p) :
    Tree t.mem (Isa.upd owner (s.regs R.heap) (s.regs R.a)) (t.regs R.heap) a (f a) 24 0 p := by
  have := inv.layout.heap.1
  have := rec.fresh.range inv.layout
  refine tree.move (by rw [rec.heap]; have := hole.heap; omega) ?_ (fun _ _ => rfl)
  intro q b
  have := b.start
  have := b.bound
  have := target.apart inv root ne b
  exact ⟨ite_eq_right (show q ≠ s.regs R.heap by omega),fun j lo hi =>
    rec.writes hole j (by omega) (.inr (by omega)) (by omega) (by omega) (.inl (by omega))⟩

private theorem Recorded.otherRoot (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (live : Root addr s a) (ne : a ≠ s.regs R.a) : t.mem (5000000+a) = s.mem (5000000+a) := by
  have := inv.layout.heap.1
  have := rec.fresh.range inv.layout
  have := live.bounds inv
  have old : a ≠ t.regs R.node := fun eq => rec.fresh.notRoot inv (eq ▸ live)
  have sl := hole.slot
  unfold Slot at sl
  exact rec.writes hole _ (by omega) (.inr (by omega)) (by omega) (by omega) (.inl (by omega))

private theorem Recorded.forest (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (root : Root addr s (s.regs R.a)) (all : Trees addr s f owner)
    (target : Target s owner l) (tree : Rebuilt s t f owner) : Forest addr t (extend s t f) := by
  refine ⟨Isa.upd owner (s.regs R.heap) (s.regs R.a),?_⟩
  intro a live
  by_cases eq : a = s.regs R.a
  · subst a
    rw [extend,enter.same]
    exact .inr tree
  have same : extend s t f a = f a := funext fun _ => enter.other (.inl eq)
  rw [same]
  rcases rec.root inv hole live with old | rfl
  · rw [rec.otherRoot inv hole old eq]
    exact (all a old).imp_right (rec.other inv hole root target eq)
  · refine .inl ⟨rec.empty,fun k => ?_⟩
    by_cases empty : f (t.regs R.node) k = 0
    · exact empty
    · exact False.elim (rec.fresh.notRoot inv (inv.rows empty).1)

theorem Recorded.vacant (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w (rootWord s))
    (root : Root addr s (s.regs R.a)) (all : Trees addr s f owner) (bound : band 24 0 (key s))
    (empty : ∀ k, f (s.regs R.a) k = 0) (slot : w.regs R.slot = rootWord s) :
    Forest addr t (extend s t f) := by
  have := rec.fresh.range inv.layout
  apply rec.forest inv hole root all (.inl rfl)
  unfold Rebuilt
  rw [← slot,rec.publish]
  exact Tree.singleton bound (by omega) (by omega) fun _ _ => empty _

theorem Recorded.branched (rec : Recorded s w t) (inv : Inv addr s f) (fork : Forked s w l i c)
    (root : Root addr s (s.regs R.a)) (all : Trees addr s f owner)
    (edit : Edit s.mem owner (s.regs R.heap) (s.regs R.a) (f (s.regs R.a))
      (key s) 24 0 (rootWord s) l i c) : Forest addr t (extend s t f) := by
  apply rec.forest inv fork.toHole root all edit.below
  unfold Rebuilt
  rw [rec.heap,fork.bump]
  exact edit.fix (Outside.root inv root owner) (fork.splice inv root rec)

end FormLang.Stage2.LogicParserGuest.Radix
