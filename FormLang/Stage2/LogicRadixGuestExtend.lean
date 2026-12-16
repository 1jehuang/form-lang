import FormLang.Stage2.LogicRadixGuestRecord

/-! Re-establish the two row arenas, exact charge, caller frame and all
old lookups after either kind of allocation. The only new legal root is the
address whose root `record` just initialized. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

abbrev extend (s t : St) (f : Table) := enter f (s.regs R.a) (key s) (t.regs R.node)

variable {s w t : St} {addr : Names} {f : Table} {l p a k b y x : Nat}

theorem enter.same (f : Table) (a k x : Nat) : enter f a k x a = Isa.upd (f a) k x :=
  funext fun _ => ite_eq_left rfl

theorem enter.here (f : Table) (a k x : Nat) : enter f a k x a k = x := by
  rw [enter.same]; exact ite_eq_left rfl

theorem enter.other (ne : b ≠ a ∨ y ≠ k) : enter f a k x b y = f b y := by
  unfold enter; split
  · rename_i eq; exact ite_eq_right (ne.resolve_left (not_not_intro eq))
  · rfl

theorem enter.extendsTable (zero : f a k = 0) : Extends f (enter f a k x) := by
  intro b y live
  apply enter.other
  by_cases eq : b = a
  · subst b; exact .inr fun h => live (h.symm ▸ zero)
  · exact .inl eq

theorem Recorded.returns (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (zero : f (s.regs R.a) (key s) = 0) : Returns s t f (extend s t f) := by
  have := rec.fresh.range inv.layout
  exact ⟨rec.regs,enter.extendsTable zero,enter.here _ _ _ _,by omega,
    .inr ⟨zero,rfl,rec.counts,rec.empty,l,hole.slot,rec.heap.symm ▸ hole.heap,rec.writes hole⟩,
    rec.keep inv hole⟩

theorem Recorded.first (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l) :
    t.mem 5002 = s.mem 5002 := rec.keep inv hole _ (by decide) (.inl (by omega))

theorem Recorded.layout (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l) : Layout t := by
  have first := rec.first inv hole
  have count := rec.counts
  unfold Counts at count
  have := inv.layout.lists
  refine ⟨by rw [first]; exact inv.layout.first,?_,rec.budget,?_,?_⟩
  · obtain ⟨j,out,n⟩ := inv.layout.count
    rw [rec.regs R.indices (by decide),first]
    split at count
    · exact ⟨j,count.2.2.2.trans out,count.2.2.1.trans n⟩
    · refine ⟨j+1,by omega,?_⟩
      rw [Nat.succ_mul]; omega
  · have := rec.cap
    split at count <;> omega
  · rw [rec.heap]
    have := hole.bound
    have := hole.heap
    have := inv.layout.heap
    omega

private theorem row_append {start stop : Nat} (lo : start ≤ stop) (eq : stop % 3 = start % 3) :
    Row start (stop+3) p ↔ Row start stop p ∨ p = stop := by
  unfold Row; omega

theorem Recorded.public (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l) :
    Public t p ↔ Public s p ∨ p = t.regs R.node ∧ s.regs R.tag ≠ 5 := by
  obtain ⟨j,out,_⟩ := inv.layout.count
  have counts := rec.counts
  unfold Counts at counts
  unfold Public
  rw [rec.first inv hole]
  split at counts
  · rename_i eq; simp [counts.2.2.2,eq]
  · rename_i ne
    rw [counts.2.2.2,row_append inv.layout.bounds.1 (by omega),counts.1]
    simp [ne]

theorem Recorded.privateRow (rec : Recorded s w t) (inv : Inv addr s f) :
    Private t p ↔ Private s p ∨ p = t.regs R.node ∧ s.regs R.tag = 5 := by
  obtain ⟨lo,_,eq⟩ := inv.layout.lists
  have counts := rec.counts
  unfold Counts at counts
  unfold Private
  split at counts
  · rename_i yes
    rw [counts.2.1,row_append lo eq,counts.1]; simp [yes]
  · rename_i ne; simp [counts.2.1,ne]

theorem Recorded.root (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (r : Root addr t a) : Root addr s a ∨ a = t.regs R.node := by
  cases r with
  | unit => exact .inl .unit
  | head => exact .inl .head
  | name live => exact .inl (.name live)
  | formula row => exact ((rec.public inv hole).mp row).imp Root.formula And.left
  | list row => exact ((rec.privateRow inv).mp row).imp Root.list And.left

private theorem new_item (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216) :
    Item t (s.regs R.a) (key s) (t.regs R.node) := by
  refine ⟨by rw [rec.tag]; exact tag,rec.left,by rw [rec.right]; exact right,
    by rw [rec.tag,rec.right],?_⟩
  rw [rec.tag]
  split
  · rename_i eq; exact (rec.privateRow inv).mpr (.inr ⟨rfl,eq⟩)
  · rename_i ne; exact (rec.public inv hole).mpr (.inr ⟨rfl,ne⟩)

private theorem old_item (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (old : Item s a k p) : Item t a k p := by
  refine old.move (fun row => (rec.public inv hole).mpr (.inl row))
    (fun row => (rec.privateRow inv).mpr (.inl row)) ?_
  intro j lo hi
  have := rec.fresh.apart inv.layout old.row
  have := inv.layout.range old.row
  have := hole.slot.low
  have := inv.layout.heap.1
  exact rec.writes hole j (by omega) (by omega) (by omega) (by omega) (.inl (by omega))

private theorem Recorded.rows (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (root : Root addr s (s.regs R.a)) (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216)
    (live : extend s t f a k ≠ 0) : Root addr t a ∧ Item t a k (extend s t f a k) := by
  have lift {q} (old : Root addr s q) : Root addr t q := old.move
    (fun _ row => (rec.public inv hole).mpr (.inl row))
    (fun _ row => (rec.privateRow inv).mpr (.inl row))
  by_cases hit : a = s.regs R.a ∧ k = key s
  · obtain ⟨rfl,rfl⟩ := hit
    rw [extend,enter.here]
    exact ⟨lift root,new_item rec inv hole tag right⟩
  · have ne : a ≠ s.regs R.a ∨ k ≠ key s := by omega
    rw [extend,enter.other ne] at live ⊢
    obtain ⟨r,it⟩ := inv.rows live
    exact ⟨lift r,old_item rec inv hole it⟩

theorem Recorded.inv (rec : Recorded s w t) (inv : Inv addr s f) (hole : Hole s w l)
    (root : Root addr s (s.regs R.a)) (tag : s.regs R.tag ≤ 5) (right : s.regs R.b < 1943216)
    (zero : f (s.regs R.a) (key s) = 0) (forest : Forest addr t (extend s t f)) :
    Inv addr t (extend s t f) := by
  refine ⟨inv.names,rec.layout inv hole,?_,?_,fun live => rec.rows inv hole root tag right live,?_,forest⟩
  · rw [rec.keep inv hole 524286 (by decide) (.inl (by omega)),
      rec.keep inv hole 524287 (by decide) (.inl (by omega))]
    exact inv.pending
  · intro i bound
    rw [rec.keep inv hole _ (by omega) (.inl (by omega))]; exact inv.powers i bound
  · intro q row
    rw [rec.public inv hole,rec.privateRow inv] at row
    by_cases eq : q = t.regs R.node
    · exact ⟨_,_,(enter.here f (s.regs R.a) (key s) _).trans eq.symm⟩
    have old : Public s q ∨ Private s q := row.imp
      (fun x => x.resolve_right (fun y => eq y.1)) (fun x => x.resolve_right (fun y => eq y.1))
    obtain ⟨a,k,ptr⟩ := inv.full old
    have nz : f a k ≠ 0 := by rw [ptr]; have := inv.layout.range old; omega
    exact ⟨a,k,(enter.extendsTable zero nz).trans ptr⟩

end FormLang.Stage2.LogicParserGuest.Radix
