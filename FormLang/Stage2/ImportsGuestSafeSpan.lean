import FormLang.Stage2.ImportsGuestSafeIntern

/-! At `span` the just-written source pointer is provisional. Preserve
the old dictionary until the first zero has actually been observed. The
byte counter pays for the new ticket exactly, even on the small layout. -/
namespace FormLang.Stage2.ImportsGuest.Safety

def Layout (base lim : Nat) :=
  base = 524288 ∧ lim = 917504 ∨ base = 2700000 ∧ lim = 4797152

def Root (s : St) := Node (s.regs R.heap) (s.regs R.root) ∧ s.mem (s.regs R.root+3) ≠ 0

structure Indexed (base : Nat) (xs : Tickets) (s : St) : Prop where
  db : Heap true (s.regs R.limit) (s.regs R.heap) s.mem xs
  layout : Layout base (s.regs R.limit)
  lo : base ≤ s.regs R.p
  hi : s.regs R.p < s.regs R.limit
  budget : s.regs R.budget ≤ 786432
  total : s.regs R.raw ≤ s.regs R.budget
  count : s.regs R.raw = weight xs
  charge : s.regs R.heap + 5 * (base + s.regs R.raw) ≤ 4800000 + 5 * s.regs R.p
  phase : s.regs R.mode = 0 ∨ Root s

variable {s t : St} {base p : Nat} {xs : Tickets} {m : Ram}

theorem Indexed.bound (a : Indexed base xs s) :
    s.regs R.heap + 5 * (s.regs R.limit - s.regs R.p + s.regs R.raw) ≤ 15285760 := by
  have cap := a.charge
  have hi := a.hi
  have layout := a.layout
  unfold Layout at layout; omega

theorem Indexed.name (a : Indexed base xs s) (x : Intern true xs s t)
    (lt : t.regs R.p < s.regs R.limit) : Indexed base xs t := by
  have lim := x.limit
  have lo := a.lo
  have pos := x.pos
  have charge := a.charge
  have growth := x.growth
  refine ⟨by rw [lim]; exact x.db,by rw [lim]; exact a.layout,by omega,by omega,
    by rw [x.budget]; exact a.budget,by rw [x.raw,x.budget]; exact a.total,x.raw.trans a.count,
    by rw [x.raw]; omega,?_⟩
  rcases a.phase with first | ⟨root,nz⟩
  · exact .inl (x.mode.trans first)
  · right; unfold Root; rw [x.root,x.ptr _ root]; exact ⟨root.grow x.mono,nz⟩

private structure Span (base : Nat) (xs : Tickets) (m : Ram) (p : Nat) (s : St) : Prop where
  db : Heap true (s.regs R.limit) (s.regs R.heap) m xs
  layout : Layout base (s.regs R.limit)
  lo : base ≤ p
  le : p ≤ s.regs R.p
  mem : s.mem = Isa.upd m (s.regs R.node+3) p
  live : ∀ i, p ≤ i → i < s.regs R.p → m i ≠ 0
  budget : s.regs R.budget ≤ 786432
  total : s.regs R.raw ≤ s.regs R.budget
  count : s.regs R.raw = weight xs + (s.regs R.p - p)
  charge : s.regs R.heap + 5 * (base + s.regs R.raw) ≤ 4800000 + 5 * s.regs R.p
  node : Node (s.regs R.heap) (s.regs R.node)
  root : Root s

private theorem Span.finish (a : Span base xs m p s) (lt : s.regs R.p < s.regs R.limit)
    (zero : m (s.regs R.p) = 0) : Indexed base ((s.regs R.node,s.regs R.p - p) :: xs) s := by
  have layout := a.layout
  have lo := a.lo
  unfold Layout at layout
  have text : Text m p (s.regs R.p) (s.regs R.limit) :=
    ⟨by omega,lt,a.le,zero,a.live⟩
  refine ⟨by rw [a.mem]; exact a.db.bind a.node text,a.layout,Nat.le_trans lo a.le,lt,
    a.budget,a.total,?_,a.charge,.inr a.root⟩
  rw [a.count, Nat.add_comm]; rfl

private theorem span (a : Span base xs m p s)
    (next : ∀ {ys t}, Indexed base ys t → Root t → Node (t.regs R.heap) (t.regs R.node) →
      p ≤ t.regs R.p → Guard B.next_file t) : Guard B.span s := by
  induction fuel : s.regs R.limit - s.regs R.p using Nat.strongRecOn generalizing s with
  | ind fuel ih =>
    refine .check ⟨trivial,trivial⟩ ?_
    intro hit
    have lt : s.regs R.p < s.regs R.limit := Nat.lt_of_not_ge (of_decide_eq_false hit)
    have layout := a.layout
    unfold Layout at layout
    have high := a.node.2.1
    have floor := a.node.1
    have lo := a.le
    have charge := a.charge
    have eq : s.mem (s.regs R.p) = m (s.regs R.p) := by
      rw [a.mem,Isa.upd,ite_eq_right (by omega)]
    have ptr : s.mem (s.regs R.node + 3) = p := by rw [a.mem,Isa.upd,ite_eq_left rfl]
    refine .assign (by import_bounds) (.branch ⟨trivial,trivial⟩ ?_ ?_)
    · intro zero
      have fin := a.finish lt (eq ▸ (show s.mem (s.regs R.p) = 0 from of_decide_eq_true zero))
      exact next (ys := (s.regs R.node,s.regs R.p - p) :: xs)
        ⟨fin.db,fin.layout,fin.lo,fin.hi,fin.budget,fin.total,fin.count,fin.charge,.inr a.root⟩
        a.root a.node lo
    intro nz
    have live : s.mem (s.regs R.p) ≠ 0 := of_decide_eq_false nz
    rw [eq] at live
    have budget := a.budget
    have total := a.total
    refine .skip ⟨trivial,trivial⟩ (.assign (by import_bounds) (.check ⟨trivial,trivial⟩ ?_))
    intro room
    have cap : s.regs R.raw + 1 ≤ s.regs R.budget := Nat.le_of_not_gt (of_decide_eq_false room)
    have baseLo := a.lo
    have add : s.mem (s.regs R.node + 3) + 131072 < 2^64 := by omega
    refine .skip ⟨trivial,⟨by import_bounds,trivial,add⟩⟩ (.assign (by import_bounds) (.jump ?_))
    refine ih (s.regs R.limit - (s.regs R.p + 1)) (by omega)
      ⟨a.db,a.layout,a.lo,Nat.le_succ_of_le lo,a.mem,?_,budget,cap,?_,?_,a.node,a.root⟩ rfl
    · intro i low up
      change i < s.regs R.p + 1 at up
      by_cases eqp : i = s.regs R.p
      · rw [eqp]; exact live
      exact a.live _ low (by omega)
    · change s.regs R.raw + 1 = weight xs + (s.regs R.p + 1 - p)
      have := a.count; omega
    · change s.regs R.heap + 5 * (base + (s.regs R.raw + 1)) ≤ 4800000 + 5 * (s.regs R.p + 1)
      omega

private theorem source (a : Indexed base xs s) (node : Node (s.regs R.heap) (s.regs R.node))
    (root : s.regs R.root = s.regs R.node ∨ Root s)
    (next : ∀ {ys t}, Indexed base ys t → Root t → Node (t.regs R.heap) (t.regs R.node) →
      s.regs R.p + 1 ≤ t.regs R.p → Guard B.next_file t) : Guard B.source s := by
  have layout := a.layout
  unfold Layout at layout
  have hi := a.hi
  have lo := a.lo
  have charge := a.charge
  have bound := node.2.1
  refine .assign (by import_bounds) (.store (by import_bounds) (.label (span (xs := xs) (m := s.mem) ?_ next)))
  refine ⟨a.db,a.layout,Nat.le_succ_of_le lo,Nat.le_refl _,rfl,?_,a.budget,a.total,?_,?_,node,?_⟩
  · intro i l h; exact False.elim (Nat.not_lt_of_ge l h)
  · change s.regs R.raw = weight xs + (s.regs R.p + 1 - (s.regs R.p + 1))
    rw [Nat.sub_self,Nat.add_zero]; exact a.count
  · change s.regs R.heap + 5 * (base + s.regs R.raw) ≤ 4800000 + 5 * (s.regs R.p+1); omega
  · change Node (s.regs R.heap) (s.regs R.root) ∧
      Isa.upd s.mem (s.regs R.node+3) (s.regs R.p+1) (s.regs R.root+3) ≠ 0
    rcases root with eq | ⟨n,nz⟩
    · rw [eq,Isa.upd,ite_eq_left rfl]; exact ⟨node,Nat.succ_ne_zero _⟩
    · refine ⟨n,?_⟩; rw [Isa.upd]; split <;> omega

theorem indexedName (a : Indexed base xs s) (node : Node (s.regs R.heap) (s.regs R.node))
    (start : s.regs R.start < s.regs R.p)
    (next : ∀ {ys t}, Indexed base ys t → Root t → Node (t.regs R.heap) (t.regs R.node) →
      s.regs R.p + 1 ≤ t.regs R.p → Guard B.next_file t) : Guard B.indexed_name s := by
  have layout := a.layout
  unfold Layout at layout
  have hi := a.hi
  have bound := node.2.1
  have cap := a.bound
  refine .skip ⟨trivial,trivial⟩ (.skip (by import_bounds) (.skip (by import_bounds) ?_))
  refine .branch ⟨trivial,trivial⟩ (fun later => source a node (.inr
    (a.phase.resolve_left (of_decide_eq_true later))) next) ?_
  intro first
  have eq : s.regs R.mode = 0 := by
    have : ¬ s.regs R.mode ≠ 0 := of_decide_eq_false first
    omega
  exact .assign trivial (.label (source ⟨a.db,a.layout,a.lo,a.hi,a.budget,a.total,a.count,a.charge,
    .inl eq⟩ node (.inl rfl) next))

end FormLang.Stage2.ImportsGuest.Safety
