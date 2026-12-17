import FormLang.Stage2.ModuleGuestSafeRules

/-! Only link cells and completed statement intervals are ever used as
pointers. Allocation clears the start field; the sixth word is dead until
`goal` writes both endpoints. No zero-fill of private storage is needed. -/
namespace FormLang.Stage2.ModuleGuest.Safety

abbrev Mem := Nat → Nat

def Node (h i : Nat) := 3700000 ≤ i ∧ i + 6 ≤ h ∧ i % 6 = 4

def Link (h i : Nat) :=
  i = 5000 ∨ (3700000 ≤ i ∧ i < h ∧ (i % 6 = 5 ∨ i % 6 = 0))

def Outside (i : Nat) := i ≠ 5000 ∧ (i < 3700000 ∨ 8500000 ≤ i)

def Same (m n : Mem) := ∀ i, Outside i → n i = m i

structure Forest (h : Nat) (m : Mem) : Prop where
  floor : 3700000 ≤ h
  stride : h % 6 = 4
  links : ∀ i, Link h i → m i = 0 ∨ i < m i ∧ Node h (m i)
  goals : ∀ i, Node h i → m (i+4) = 0 ∨ m (i+4) < m (i+5) ∧ m (i+5) ≤ 9286433

variable {h g i j a c b : Nat} {m n o : Mem}

theorem Same.refl : Same m m := fun _ _ => rfl

theorem Same.trans (f : Same m n) (k : Same n o) : Same m o :=
  fun i hi => (k i hi).trans (f i hi)

theorem Node.grow (ok : Node h i) (le : h ≤ g) : Node g i :=
  ⟨ok.1,Nat.le_trans ok.2.1 le,ok.2.2⟩

theorem Link.lt (link : Link h i) (floor : 3700000 ≤ h) : i < h := by
  unfold Link at link; omega

theorem Forest.empty (zero : m 5000 = 0) : Forest 3700000 m := by
  refine ⟨Nat.le_refl _,by decide,?_,?_⟩
  · rintro i (rfl | bad)
    · exact .inl zero
    · omega
  · intro a ha; unfold Node at ha; omega

private theorem apart (l : Link h i) (p : Node h j) : i ≠ j+4 ∧ i ≠ j+5 := by
  unfold Link at l; unfold Node at p; omega

private theorem separate (p : Node h i) (q : Node h j) (ne : i ≠ j) : i+6 ≤ j ∨ j+6 ≤ i := by
  unfold Node at *; omega

theorem Forest.frame (f : Forest h m)
    (same : ∀ i, i = 5000 ∨ 3700000 ≤ i ∧ i < h → n i = m i) : Forest h n := by
  refine ⟨f.floor,f.stride,?_,?_⟩
  · intro i l
    rw [same i (l.imp_right fun t => ⟨t.1,t.2.1⟩)]
    exact f.links i l
  · intro j p
    have lo := p.1
    have hi := p.2.1
    rw [same _ (.inr ⟨by omega,by omega⟩),same _ (.inr ⟨by omega,by omega⟩)]
    exact f.goals j p

theorem Forest.mark (f : Forest h m) (p : Node h i) : Forest h (Isa.upd m (i+3) 1) := by
  refine ⟨f.floor,f.stride,?_,?_⟩
  · intro j l
    have ne : j ≠ i+3 := by unfold Link at l; unfold Node at p; omega
    rw [Isa.upd,ite_eq_right ne]; exact f.links _ l
  · intro j q
    have ne : j+4 ≠ i+3 ∧ j+5 ≠ i+3 := by unfold Node at *; omega
    rw [Isa.upd,ite_eq_right ne.1,Isa.upd,ite_eq_right ne.2]; exact f.goals _ q

theorem Forest.goal (f : Forest h m) (p : Node h i) (lt : a < b) (hi : b ≤ 9286433) :
    Forest h (Isa.upd (Isa.upd m (i+4) a) (i+5) b) := by
  refine ⟨f.floor,f.stride,?_,?_⟩
  · intro j l
    obtain ⟨n4,n5⟩ := apart l p
    rw [Isa.upd,ite_eq_right n5,Isa.upd,ite_eq_right n4]; exact f.links _ l
  · intro j q
    by_cases eq : i = j
    · subst j
      right
      simp only [Isa.upd,ite_eq_right (show i+4 ≠ i+5 by omega),ite_true]
      exact ⟨lt,hi⟩
    · have := separate p q eq
      iterate 4 rw [Isa.upd,ite_eq_right (by omega)]
      exact f.goals _ q

/-- The precise store sequence at the allocation cursor. -/
def graft (m : Mem) (i h c : Nat) :=
  let n := Isa.upd m i h
  let n := Isa.upd n h c
  let n := Isa.upd n (h+1) 0
  let n := Isa.upd n (h+2) 0
  let n := Isa.upd n (h+3) 0
  Isa.upd n (h+4) 0

private theorem graft_off (away : a < h ∨ h+4 < a) : graft m i h c a = Isa.upd m i h a := by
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

theorem graft_same (floor : 3700000 ≤ h) (bound : h+6 ≤ 8500000) (l : Link h i) :
    Same m (graft m i h c) := by
  intro j outside
  unfold Outside at outside
  have lt := l.lt floor
  have ne : j ≠ i := by unfold Link at l; omega
  rw [graft_off (by omega),Isa.upd,ite_eq_right ne]

theorem Forest.extend (f : Forest h m) (l : Link h i) : Forest (h+6) (graft m i h c) := by
  have floor := f.floor
  have stride := f.stride
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j hj
    by_cases old : j < h
    · rw [graft_off (.inl old),Isa.upd]; split
      · exact .inr ⟨old,floor,Nat.le_refl _,stride⟩
      · have live : Link h j := hj.imp_right fun t => ⟨t.1,old,t.2.2⟩
        exact (f.links j live).imp_right fun ⟨inc,node⟩ => ⟨inc,node.grow (by omega)⟩
    · left
      unfold Link at hj
      apply graft_new <;> omega
  · intro j q
    by_cases eq : j = h
    · left; exact graft_new (by omega) (by omega)
    · have live : Node h j := by unfold Node at *; omega
      have := live.2.1
      obtain ⟨n4,n5⟩ := apart l live
      rw [graft_off (.inl (by omega)),Isa.upd,ite_eq_right (Ne.symm n4),
          graft_off (.inl (by omega)),Isa.upd,ite_eq_right (Ne.symm n5)]
      exact f.goals _ live

end FormLang.Stage2.ModuleGuest.Safety
