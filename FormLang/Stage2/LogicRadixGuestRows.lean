import FormLang.Stage2.LogicRadixGuestFrame

/-! Readback of *allocated* triples before erasure. `physical_iff` deliberately
requires a row of one of the two arenas rather than mere equality of three
RAM cells. Dirty words at a future allocation are not a table hit. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

variable {addr : Names} {s t : St} {f g : Table} {a b tag p : Nat}

theorem Item.physical (it : Item s a (8*b+tag) p) (small : tag < 8) :
    s.mem (p+524288) = tag ∧ s.mem (p+524289) = a ∧ s.mem (p+524290) = b := by
  have := it.key
  have := it.tag
  exact ⟨by omega,it.left,by omega⟩

theorem Inv.physical (inv : Inv addr s f) (nz : f a (8*b+tag) ≠ 0) (small : tag < 8) :
    s.mem (f a (8*b+tag)+524288) = tag ∧ s.mem (f a (8*b+tag)+524289) = a ∧
    s.mem (f a (8*b+tag)+524290) = b := (inv.rows nz).2.physical small

theorem Inv.public (inv : Inv addr s f) (nz : f a (8*b+tag) ≠ 0) (small : tag < 5) :
    Public s (f a (8*b+tag)) := by
  have arena := (inv.rows nz).2.arena
  rwa [(inv.physical nz (by omega)).1,ite_eq_right (Nat.ne_of_lt small)] at arena

theorem Inv.privateRow (inv : Inv addr s f) (nz : f a (8*b+5) ≠ 0) : Private s (f a (8*b+5)) := by
  have arena := (inv.rows nz).2.arena
  rwa [(inv.physical nz (by decide)).1,ite_eq_left rfl] at arena

theorem Inv.read (inv : Inv addr s f) (row : Public s p ∨ Private s p) :
    f (s.mem (p+524289)) (8*s.mem (p+524290) + s.mem (p+524288)) = p := by
  obtain ⟨a,k,ptr⟩ := inv.full row
  have := inv.layout.range row
  have it := (inv.rows (show f a k ≠ 0 by omega)).2
  rw [ptr] at it
  rw [it.left,it.key]; exact ptr

theorem Inv.physical_iff (inv : Inv addr s f) (small : tag < 8) :
    f a (8*b+tag) = p ∧ p ≠ 0 ↔ (Public s p ∨ Private s p) ∧
      s.mem (p+524288) = tag ∧ s.mem (p+524289) = a ∧ s.mem (p+524290) = b := by
  constructor
  · rintro ⟨rfl,nz⟩
    exact ⟨(inv.rows nz).2.row,inv.physical nz small⟩
  · rintro ⟨row,tag',a',b'⟩
    have eq := inv.read row
    rw [tag',a',b'] at eq
    exact ⟨eq,by have := inv.layout.range row; omega⟩

/-- Equality of live pointers recovers *all* inputs, including `a` which is
not part of the comparison in `leaf`. The converse holds by lookup alone. -/
theorem Inv.canonical (inv : Inv addr s f) {a' b' tag' : Nat}
    (live : f a (8*b+tag) ≠ 0) (small : tag < 8) (small' : tag' < 8) :
    f a (8*b+tag) = f a' (8*b'+tag') ↔ tag = tag' ∧ a = a' ∧ b = b' := by
  refine ⟨fun eq => ?_,by rintro ⟨rfl,rfl,rfl⟩; rfl⟩
  obtain ⟨x,y,z⟩ := inv.physical live small
  obtain ⟨x',y',z'⟩ := inv.physical (show f a' (8*b'+tag') ≠ 0 by rwa [← eq]) small'
  rw [← eq] at x' y' z'
  exact ⟨x.symm.trans x',y.symm.trans y',z.symm.trans z'⟩

theorem Returns.physical (ret : Returns s t f g) (post : Inv addr t g) (tag : s.regs R.tag ≤ 5) :
    t.mem (t.regs R.node+524288) = s.regs R.tag ∧ t.mem (t.regs R.node+524289) = s.regs R.a ∧
    t.mem (t.regs R.node+524290) = s.regs R.b :=
  ((post.physical_iff (show s.regs R.tag < 8 by omega)).mp ⟨ret.found,ret.live⟩).2

theorem Returns.reuse (ret : Returns s t f g) (old : f (s.regs R.a) (key s) ≠ 0) :
    t.regs R.node = f (s.regs R.a) (key s) ∧ g = f ∧ t.mem = s.mem ∧
    t.regs R.out = s.regs R.out ∧ t.regs R.n = s.regs R.n ∧ t.regs R.heap = s.regs R.heap :=
  ⟨ret.found.symm.trans (ret.extendsTable old),ret.outcome.resolve_right fun add => old add.miss⟩

theorem Returns.fresh (ret : Returns s t f g) (miss : f (s.regs R.a) (key s) = 0) :
    Added s t f g := by
  refine ret.outcome.resolve_left fun old => ret.live ?_
  rw [← ret.found,old.1,miss]

end FormLang.Stage2.LogicParserGuest.Radix
