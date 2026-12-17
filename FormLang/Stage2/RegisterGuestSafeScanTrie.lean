import FormLang.Stage2.RegisterGuestSafetyCuts

/-! Only live link cells are followed. A non-null edge points strictly
forward into a complete five-word node. This both bounds a sibling search
and permits extension without reading any part of the free arena. -/
namespace FormLang.Stage2.RegisterGuest.Safety.Lexing

/-- Root, next-sibling and first-child pointer cells. -/
def Link (heap i : Nat) :=
  i = 5050 ∨ (2000000 ≤ i ∧ i < heap ∧ (i % 5 = 1 ∨ i % 5 = 2))

structure Forest (heap : Nat) (m : Nat → Nat) : Prop where
  floor : 2000000 ≤ heap
  stride : heap % 5 = 0
  links : ∀ i, Link heap i → m i = 0 ∨ i < m i ∧ Node heap (m i)
  labels : Labels heap m

variable {h i a c : Nat} {m n : Nat → Nat}

theorem Link.lt (link : Link h i) (floor : 2000000 ≤ h) : i < h := by
  unfold Link at link; omega

theorem Forest.empty (zero : m 5050 = 0) : Forest 2000000 m := by
  refine ⟨Nat.le_refl _,by decide,?_,?_⟩
  · rintro i (rfl | bad)
    · exact .inl zero
    · omega
  · intro a ha; unfold Node at ha; omega

theorem Forest.frame (f : Forest h m) (same : ∀ j, j = 5050 ∨ 2000000 ≤ j → n j = m j) :
    Forest h n := by
  refine ⟨f.floor,f.stride,?_,?_⟩
  · intro j hj
    rw [same j (hj.imp_right And.left)]
    exact f.links j hj
  · intro b hb
    rw [same _ (.inr (Nat.le_trans hb.1 (Nat.le_add_right _ _)))]
    exact f.labels b hb

/-- The exact writes at `allocate` and `fill_node`, including the last
word that will later hold the address of a label. -/
def graft (m : Nat → Nat) (i h c : Nat) :=
  let n := Isa.upd m i h
  let n := Isa.upd n h c
  let n := Isa.upd n (h+1) 0
  let n := Isa.upd n (h+2) 0
  let n := Isa.upd n (h+3) 0
  Isa.upd n (h+4) 0

private theorem graft_old (lt : a < h) : graft m i h c a = Isa.upd m i h a := by
  unfold graft
  change Isa.upd _ (h+4) 0 a = _
  iterate 5 rw [Isa.upd,ite_eq_right (by omega)]

private theorem graft_new (lo : h < a) (hi : a ≤ h+4) : graft m i h c a = 0 := by
  unfold graft
  change Isa.upd _ (h+4) 0 a = _
  iterate 4
    rw [Isa.upd]; split
    · rfl
  omega

theorem Forest.extend (f : Forest h m) (link : Link h i) : Forest (h+5) (graft m i h c) := by
  have floor := f.floor
  have stride := f.stride
  have lt := link.lt floor
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j hj
    by_cases old : j < h
    · rw [graft_old old,Isa.upd]
      split
      · exact .inr ⟨old,floor,Nat.le_refl _,stride⟩
      · have live : Link h j := by unfold Link at *; omega
        exact (f.links j live).imp_right fun ⟨inc,lo,hi,align⟩ =>
          ⟨inc,lo,by omega,align⟩
    · left
      unfold Link at hj
      apply graft_new <;> omega
  · intro b hb
    unfold Node at hb
    by_cases old : b+4 < h
    · have ne : b+4 ≠ i := by unfold Link at link; omega
      rw [graft_old old,Isa.upd,ite_eq_right ne]
      exact f.labels _ ⟨hb.1,by omega,hb.2.2⟩
    · rw [graft_new (by omega) (by omega)]; decide

/-- The input and the token prefix are disjoint from every trie write. -/
def Outside (i : Nat) := i < 2000000 ∧ i ≠ 5050

structure Match (h p k : Nat) (m : Nat → Nat) (t : St) : Prop where
  p_eq : t.regs R.p = p
  cursor : t.regs R.cursor = k
  mono : h ≤ t.regs R.heap
  limit : t.regs R.heap ≤ h+5
  same : ∀ j, Outside j → t.mem j = m j
  forest : Forest (t.regs R.heap) t.mem
  node : Node (t.regs R.heap) (t.regs R.name)

variable {s : St}

private theorem allocate (f : Forest (s.regs R.heap) s.mem) (hi : s.regs R.heap ≤ 3000000)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : ∀ {t}, Match (s.regs R.heap) (s.regs R.p) (s.regs R.cursor) s.mem t →
      Guard B.matched t) : Guard B.allocate s := by
  have floor := f.floor
  have lt := link.lt floor
  refine .assign trivial (.assign (by reg_bounds) (.store (by reg_bounds) ?_))
  iterate 5 refine .store (by reg_bounds) ?_
  refine .label (tail ⟨rfl,rfl, Nat.le_add_right _ _,Nat.le_refl _,?_,f.extend link,
    floor,Nat.le_refl _,f.stride⟩)
  intro j hj
  change graft s.mem (s.regs R.link) (s.regs R.heap) (s.regs R.ch) j = _
  unfold Outside at hj
  have ne : j ≠ s.regs R.link := by unfold Link at link; omega
  rw [graft_old (by omega),Isa.upd,ite_eq_right ne]

private theorem sibling (f : Forest (s.regs R.heap) s.mem) (hi : s.regs R.heap ≤ 3000000)
    (link : Link (s.regs R.heap) (s.regs R.link)) (name : s.regs R.name = s.mem (s.regs R.link))
    (tail : ∀ {t}, Match (s.regs R.heap) (s.regs R.p) (s.regs R.cursor) s.mem t →
      Guard B.matched t) : Guard B.sibling s := by
  induction fuel : s.regs R.heap - s.regs R.link using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => allocate f hi link tail) ?_
    intro nz
    have nonzero : s.regs R.name ≠ 0 := of_decide_eq_false nz
    have edge := f.links _ link
    rw [← name] at edge
    obtain ⟨inc,node⟩ := edge.resolve_left nonzero
    obtain ⟨lo,bound,align⟩ := node
    refine .branch (by reg_bounds) (fun _ => tail ⟨rfl,rfl,Nat.le_refl _,Nat.le_add_right _ _,
      fun _ _ => rfl,f,lo,bound,align⟩) ?_
    intro _
    refine .assign (by reg_bounds) (.assign (by reg_bounds) (.jump ?_))
    have next : Link (s.regs R.heap) (s.regs R.name + 1) := .inr ⟨by omega,by omega,by omega⟩
    exact ih (s.regs R.heap - (s.regs R.name + 1)) (by omega) f hi next rfl tail rfl

theorem letter (f : Forest (s.regs R.heap) s.mem) (hi : s.regs R.heap ≤ 3000000)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : ∀ {t}, Match (s.regs R.heap) (s.regs R.p) (s.regs R.cursor) s.mem t →
      Guard B.matched t) : Guard B.letter s := by
  have := link.lt f.floor
  exact .assign (by reg_bounds) (.label (sibling f hi link rfl tail))

end FormLang.Stage2.RegisterGuest.Safety.Lexing
