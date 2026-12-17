import FormLang.Stage2.ImportsGuestSafeGraft

/-! Safety of the resolver's forward-only sibling search and allocation. -/
namespace FormLang.Stage2.ImportsGuest.Safety
variable {s : St} {lim : Nat} {b : Bool} {xs : Tickets}

private def allocated (s : St) : St :=
  let t := setReg (setReg s R.node (s.regs R.heap)) R.heap (s.regs R.heap + 5)
  { t with mem := graft s.mem (s.regs R.link) (s.regs R.heap) (s.regs R.ch) }

private theorem fresh (db : Heap b lim (s.regs R.heap) s.mem xs)
    (link : Link (s.regs R.heap) (s.regs R.link)) : Match b lim xs s (allocated s) :=
  ⟨⟨⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,Nat.le_add_right _ _,
    fun _ lo up => graft_low db.floor link lo up, fun _ n => graft_ptr link n⟩,
    rfl,Nat.le_refl _,db.extend link,db.floor,Nat.le_refl _,db.stride⟩

private theorem allocate (db : Heap b lim (s.regs R.heap) s.mem xs) (hi : s.regs R.heap ≤ 15285765)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : ∀ {t}, Match b lim xs s t → Guard B.matched t) : Guard B.allocate s := by
  have lt := link.lt db.floor
  have addr (n : Nat) (bound : n ≤ 4) : s.regs R.heap + n < LinuxSeed.guestWords := by
    unfold LinuxSeed.guestWords; omega
  have add (n : Nat) (bound : n ≤ 5) : s.regs R.heap + n < 2 ^ 64 := by omega
  refine .assign trivial (.assign ⟨trivial,trivial,add 5 (by decide)⟩ (.store (by import_bounds) ?_))
  refine .store ⟨trivial,trivial,addr 0 (by decide)⟩ ?_
  refine .store ⟨⟨trivial,trivial,add 1 (by decide)⟩,trivial,addr 1 (by decide)⟩ ?_
  refine .store ⟨⟨trivial,trivial,add 2 (by decide)⟩,trivial,addr 2 (by decide)⟩ ?_
  refine .store ⟨⟨trivial,trivial,add 3 (by decide)⟩,trivial,addr 3 (by decide)⟩ ?_
  refine .store ⟨⟨trivial,trivial,add 4 (by decide)⟩,trivial,addr 4 (by decide)⟩ ?_
  exact .label (tail (fresh db link))

private theorem sibling (db : Heap b lim (s.regs R.heap) s.mem xs) (hi : s.regs R.heap ≤ 15285765)
    (link : Link (s.regs R.heap) (s.regs R.link)) (atLink : s.regs R.node = s.mem (s.regs R.link))
    (tail : ∀ {t}, Match b lim xs s t → Guard B.matched t) : Guard B.sibling s := by
  induction fuel : s.regs R.heap - s.regs R.link using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => allocate db hi link tail) ?_
    intro nz
    have nonzero : s.regs R.node ≠ 0 := of_decide_eq_false nz
    have edge := db.links _ link
    rw [← atLink] at edge
    obtain ⟨inc,node⟩ := edge.resolve_left nonzero
    obtain ⟨lo,bound,align⟩ := node
    refine .branch (by import_bounds) (fun _ => tail ⟨.refl s,rfl,Nat.le_add_right _ _,db,lo,bound,align⟩) ?_
    intro _
    refine .assign (by import_bounds) (.assign (by import_bounds) (.jump ?_))
    have next : Link (s.regs R.heap) (s.regs R.node + 1) := .inr ⟨by omega,by omega,by omega⟩
    refine ih (s.regs R.heap - (s.regs R.node + 1)) (by omega) db hi next rfl ?_ rfl
    intro t y
    exact tail ⟨⟨⟨y.start,y.stop,y.limit,y.mode,y.root,y.raw,y.budget,y.sp,y.out,y.requests⟩,
      y.mono,y.same,y.ptr⟩,y.cursor,y.growth,y.db,y.node⟩

theorem accepted (db : Heap b lim (s.regs R.heap) s.mem xs) (hi : s.regs R.heap ≤ 15285765)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : ∀ {t}, Match b lim xs s t → Guard B.matched t) : Guard B.accepted s := by
  have := link.lt db.floor
  refine .assign (by import_bounds) (.label (sibling db hi link rfl ?_))
  intro t y
  exact tail ⟨⟨⟨y.start,y.stop,y.limit,y.mode,y.root,y.raw,y.budget,y.sp,y.out,y.requests⟩,
    y.mono,y.same,y.ptr⟩,y.cursor,y.growth,y.db,y.node⟩

end FormLang.Stage2.ImportsGuest.Safety
