import FormLang.Stage2.ModuleGuestSafeFrame

/-! Forward links give a decreasing sibling-search measure. Hitting null
costs exactly one six-word node. Hitting an existing character costs none.
The same search is used by a declaration and every `use` premise. -/
namespace FormLang.Stage2.ModuleGuest.Safety

/-- The live caller fields across name lookup. The start of the caller's
own statement remains a valid node even if the search extends the heap. -/
structure Caller (src : St) (m : Mem) (h n t a name target split cut uses : Nat) : Prop where
  same : Same src.mem m
  mono : src.regs R.heap ≤ h
  names : n = src.regs R.names
  terms : t = src.regs R.terms
  arg : a = src.regs R.arg
  own : name = src.regs R.name
  left : target = src.regs R.target
  right : split = src.regs R.split
  length : cut = src.regs R.cut
  used : uses = src.regs R.uses

abbrev Kept (src s : St) := Caller src s.mem (s.regs R.heap) (s.regs R.names)
  (s.regs R.terms) (s.regs R.arg) (s.regs R.name) (s.regs R.target) (s.regs R.split)
  (s.regs R.cut) (s.regs R.uses)

theorem Caller.refl (s : St) : Kept s s := ⟨.refl,Nat.le_refl _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

variable {r : Row} {src s : St} {m u : Mem} {h n t a name target split cut uses : Nat}

theorem Caller.grow (old : Caller src m h n t a name target split cut uses) (same : Same m u) :
    Caller src u (h+6) n t a name target split cut uses :=
  { old with same := old.same.trans same, mono := Nat.le_trans old.mono (Nat.le_add_right _ _) }

/-- A child edge consumes the current input byte. -/
def Child (r : Row) (src : St) (start p : Nat) :=
  ∀ {t : St}, OK r (p+1) t → Kept src t → t.regs R.start = start → t.regs R.p = p →
    Node (t.regs R.heap) (t.regs R.node) → Guard B.child t

private theorem allocate (ok : OK r (s.regs R.p) s) (keep : Kept src s)
    (lo : r.base ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : Child r src (s.regs R.start) (s.regs R.p)) : Guard B.allocate s := by
  have floor := ok.forest.floor
  have limit := ok.limit (Nat.le_of_lt hi)
  have lt := link.lt floor
  have cost := ok.heap
  have paid : s.regs R.heap + 6 ≤ 3700000 + 6 * (s.regs R.p+1-r.base) := by omega
  have same := graft_same (m := s.mem) (c := s.regs R.ch) floor limit link
  refine .assign trivial (.assign (by mod_bounds) (.store (by mod_bounds) ?_))
  iterate 5 refine .store (by mod_bounds) ?_
  exact .label (tail (ok.grow same (ok.forest.extend link) paid) (keep.grow same) rfl rfl
    ⟨floor,Nat.le_refl _,ok.forest.stride⟩)

private theorem sibling (ok : OK r (s.regs R.p) s) (keep : Kept src s)
    (lo : r.base ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (value : s.regs R.node = s.mem (s.regs R.link))
    (tail : Child r src (s.regs R.start) (s.regs R.p)) : Guard B.sibling s := by
  induction fuel : s.regs R.heap - s.regs R.link using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .branch ⟨trivial,trivial⟩ (fun _ => allocate ok keep lo hi link tail) ?_
    intro nz
    have nonzero : s.regs R.node ≠ 0 := of_decide_eq_false nz
    have edge := ok.forest.links _ link
    rw [← value] at edge
    obtain ⟨inc,node⟩ := edge.resolve_left nonzero
    have limit := ok.limit (Nat.le_of_lt hi)
    have left := node.1
    have right := node.2.1
    have align := node.2.2
    refine .either (by mod_bounds) (tail (ok.mono (Nat.le_succ _)) keep rfl rfl node) ?_
    refine .assign (by mod_bounds) (.assign (by mod_bounds) (.jump ?_))
    have next : Link (s.regs R.heap) (s.regs R.node+1) := .inr ⟨by omega,by omega,by omega⟩
    exact ih (s.regs R.heap - (s.regs R.node+1)) (by omega) ok keep lo hi next rfl tail rfl

theorem lookup (ok : OK r (s.regs R.p) s) (keep : Kept src s)
    (lo : r.base ≤ s.regs R.p) (hi : s.regs R.p < r.stop)
    (link : Link (s.regs R.heap) (s.regs R.link))
    (tail : Child r src (s.regs R.start) (s.regs R.p)) : Guard B.lookup s := by
  have := link.lt ok.forest.floor
  have := ok.limit (Nat.le_of_lt hi)
  exact .assign (by mod_bounds) (.label (sibling ok keep lo hi link rfl tail))

end FormLang.Stage2.ModuleGuest.Safety
