import FormLang.Stage2.ImportsGuestSafeHeap

/-! Allocation extends the live node interval by exactly one stride.
The only mutation of older nodes is a forward link. In particular neither
the active stack nor any published source pointers need to be rechecked. -/
namespace FormLang.Stage2.ImportsGuest.Safety

variable {b : Bool} {lim h i a c : Nat} {m : Ram} {xs : Tickets}

def graft (m : Ram) (i h c : Nat) :=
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

theorem graft_low (floor : 4800000 ≤ h) (link : Link h i) (lo : 5000 < a)
    (hi : a < 4800000) : graft m i h c a = m a := by
  unfold Link at link; rw [graft_old (by omega),Isa.upd,ite_eq_right (by omega)]

theorem graft_ptr (link : Link h i) (node : Node h a) : graft m i h c (a+3) = m (a+3) := by
  unfold Link at link; unfold Node at node
  rw [graft_old (by omega),Isa.upd,ite_eq_right (by omega)]

theorem Heap.extend (f : Heap b lim h m xs) (link : Link h i) :
    Heap b lim (h+5) (graft m i h c) xs := by
  have floor := f.floor
  have stride := f.stride
  refine ⟨by omega,by omega,?_,?_⟩
  · intro j hj
    by_cases old : j < h
    · rw [graft_old old,Isa.upd]
      split
      · exact .inr ⟨old,floor,Nat.le_refl _,stride⟩
      · have live : Link h j := by unfold Link at hj ⊢; omega
        exact (f.links j live).imp_right fun ⟨inc,node⟩ => ⟨inc,node.grow (by omega)⟩
    · left; unfold Link at hj; apply graft_new <;> omega
  · intro j hj
    unfold Node at hj
    by_cases old : j < h
    · have node : Node h j := ⟨hj.1,by omega,hj.2.2⟩
      have ne : j+4 ≠ i := by unfold Link at link; omega
      rw [graft_old (show j+4 < h by have := node.2.1; omega),Isa.upd,ite_eq_right ne,graft_ptr link node]
      intro fresh nz
      obtain ⟨e,t,mem⟩ := f.sources _ node fresh nz
      refine ⟨_,t.frame ?_,mem⟩
      intro u hu; unfold InputCell at hu
      exact graft_low floor link (by omega) (by omega)
    · rw [graft_new (show h < j+3 by omega) (by omega)]
      exact fun _ bad => False.elim (bad rfl)

/-- The registers not used as temporaries by the interner. -/
structure Fixed (s t : St) : Prop where
  start : t.regs R.start = s.regs R.start
  stop : t.regs R.stop = s.regs R.stop
  limit : t.regs R.limit = s.regs R.limit
  mode : t.regs R.mode = s.regs R.mode
  root : t.regs R.root = s.regs R.root
  raw : t.regs R.raw = s.regs R.raw
  budget : t.regs R.budget = s.regs R.budget
  sp : t.regs R.sp = s.regs R.sp
  out : t.regs R.out = s.regs R.out
  requests : t.regs R.requests = s.regs R.requests

structure Change (s t : St) : Prop extends Fixed s t where
  mono : s.regs R.heap ≤ t.regs R.heap
  same : ∀ j, 5000 < j → j < 4800000 → t.mem j = s.mem j
  ptr : ∀ j, Node (s.regs R.heap) j → t.mem (j+3) = s.mem (j+3)

variable {s t u : St}

theorem Change.refl (s : St) : Change s s :=
  ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Nat.le_refl _,fun _ _ _ => rfl,fun _ _ => rfl⟩

theorem Change.trans (x : Change s t) (y : Change t u) : Change s u :=
  ⟨⟨y.start.trans x.start,y.stop.trans x.stop,y.limit.trans x.limit,y.mode.trans x.mode,
    y.root.trans x.root,y.raw.trans x.raw,y.budget.trans x.budget,y.sp.trans x.sp,
    y.out.trans x.out,y.requests.trans x.requests⟩,Nat.le_trans x.mono y.mono,
    fun j l h => (y.same j l h).trans (x.same j l h),
    fun j node => (y.ptr j (node.grow x.mono)).trans (x.ptr j node)⟩

theorem Change.read (x : Change s t) : Reads s.mem t.mem := by
  intro i hi; unfold InputCell at hi; exact x.same _ (by omega) (by omega)

structure Match (b : Bool) (lim : Nat) (xs : Tickets) (s t : St) : Prop extends Change s t where
  cursor : t.regs R.p = s.regs R.p
  growth : t.regs R.heap ≤ s.regs R.heap + 5
  db : Heap b lim (t.regs R.heap) t.mem xs
  node : Node (t.regs R.heap) (t.regs R.node)

end FormLang.Stage2.ImportsGuest.Safety
