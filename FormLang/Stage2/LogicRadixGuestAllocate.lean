import FormLang.Stage2.LogicRadixGuestFork

/-! The two allocation guards. A full private-list arena, or a public row
whose `(indices+1)` charge exceeds the limit, halts without publication.
The branch writes may already have happened in either case. -/
namespace FormLang.Stage2.LogicParserGuest.Radix

abbrev Counts (s t : St) := if s.regs R.tag = 5 then
    t.regs R.node = s.mem 5003 ∧ t.mem 5003 = s.mem 5003 + 3 ∧
      t.regs R.n = s.regs R.n ∧ t.regs R.out = s.regs R.out
  else t.regs R.node = s.regs R.out ∧ t.mem 5003 = s.mem 5003 ∧
      t.regs R.n = s.regs R.n + s.regs R.indices + 1 ∧ t.regs R.out = s.regs R.out + 3

/-- `s` is the initial `intern` state, `w` the state at `allocate`, `t`
the state at `record`. Only the private frontier can have changed in RAM
between `w` and `t`. -/
structure Reserved (s w t : St) : Prop where
  regs : ∀ r, Kept r → t.regs r = s.regs r
  heap : t.regs R.heap = w.regs R.heap
  slot : t.regs R.slot = w.regs R.slot
  counts : Counts s t
  budget : t.regs R.n ≤ 250000
  cap : t.mem 5003 ≤ 1943216
  frame : ∀ j, j ≠ 5003 → t.mem j = w.mem j

variable {s w t : St} {addr : Names} {f : Table} {l p : Nat}

private def privateRow (w : St) := store (setReg w R.node (w.mem 5003)) 5003 (w.mem 5003+3)

private def publicRow (w : St) :=
  let t := setReg w R.n (w.regs R.n + w.regs R.indices + 1)
  setReg (setReg t R.node (w.regs R.out)) R.out (w.regs R.out + 3)

private theorem rejected {p : Cursor} (inv : Inv addr s f) (hole : Hole s w l)
    (path : Run p w B.halt t) (mem : t.mem = w.mem) : Stopped p w := by
  refine ⟨t,path,?_⟩
  rw [mem,hole.low inv (by decide),hole.low inv (j := 524287) (by decide),inv.pending.1]
  exact ⟨by decide,inv.pending.2⟩

private theorem reserve_private (inv : Inv addr s f) (hole : Hole s w l)
    (ist : s.regs R.tag = 5) (room : w.mem 5003 < 1943216) : Reserved s w (privateRow w) := by
  have lo := hole.low inv (j := 5003) (by decide)
  refine ⟨?_,rfl,rfl,?_,?_,?_,fun j ne => ite_eq_right ne⟩
  · intro r keep
    exact (ite_eq_right keep.2.2.2.2.2.2.2.2.2).trans (hole.regs r keep)
  · rw [Counts,ite_eq_left ist]
    exact ⟨lo,congrArg (·+3) lo,hole.n,hole.out⟩
  · change w.regs R.n ≤ _; rw [hole.n]; exact inv.layout.limit
  · change w.mem 5003 + 3 ≤ _
    have := inv.layout.lists.2.2; omega

private theorem reserve_public (inv : Inv addr s f) (hole : Hole s w l)
    (ist : s.regs R.tag ≠ 5) (room : w.regs R.n + w.regs R.indices + 1 ≤ 250000) :
    Reserved s w (publicRow w) := by
  have lo := hole.low inv (j := 5003) (by decide)
  refine ⟨?_,rfl,rfl,?_,room,?_,fun _ _ => rfl⟩
  · intro r keep
    simp only [publicRow,setReg,ite_eq_right keep.2.2.2.2.2.2.2.2.1,
      ite_eq_right keep.2.2.2.2.2.2.2.2.2,ite_eq_right keep.2.2.2.2.2.2.1]
    exact hole.regs r keep
  · rw [Counts,ite_eq_right ist]
    refine ⟨hole.out,lo,?_,congrArg (·+3) hole.out⟩
    change w.regs R.n + w.regs R.indices + 1 = _
    rw [hole.n,hole.regs R.indices (by decide)]
  · change w.mem 5003 ≤ _; rw [lo]; exact inv.layout.lists.2.1

def Affordable (s : St) := if s.regs R.tag = 5 then s.mem 5003 < 1943216
  else s.regs R.n + s.regs R.indices + 1 ≤ 250000

theorem allocate_run (inv : Inv addr s f) (hole : Hole s w l) :
    (Stopped B.allocate w ∧ ¬Affordable s) ∨ ∃ t, Run B.allocate w B.record t ∧ Reserved s w t := by
  have tag := hole.regs R.tag (by decide)
  by_cases list : w.regs R.tag = 5
  · by_cases room : w.mem 5003 < 1943216
    · exact .inr ⟨privateRow w,.yes (decide_eq_true list) (.assign
        (.no (decide_eq_false (Nat.not_le.mpr room)) (.store (.label .refl)))),
        reserve_private inv hole (tag.symm.trans list) room⟩
    · refine .inl ⟨rejected (t := setReg w R.node (w.mem 5003)) inv hole (.yes (decide_eq_true list)
        (.assign (.yes (decide_eq_true (Nat.le_of_not_gt room)) .refl))) rfl,?_⟩
      rw [Affordable,← tag,ite_eq_left list,← hole.low inv (j := 5003) (by decide)]
      exact room
  · by_cases room : w.regs R.n + w.regs R.indices + 1 > 250000
    · refine .inl ⟨rejected (t := setReg w R.n (w.regs R.n + w.regs R.indices + 1)) inv hole
        (.no (decide_eq_false list) (.assign (.yes (decide_eq_true room) .refl))) rfl,?_⟩
      rw [Affordable,← tag,ite_eq_right list,← hole.n,← hole.regs R.indices (by decide)]
      exact Nat.not_le.mpr room
    · exact .inr ⟨publicRow w,.no (decide_eq_false list) (.assign (.no (decide_eq_false room)
        (.assign (.assign (.jump .refl))))),reserve_public inv hole (by rwa [← tag])
          (Nat.le_of_not_gt room)⟩

def Fresh (s : St) (p : Nat) := p = s.regs R.out ∨ p = s.mem 5003 ∧ p + 3 ≤ 1943216

theorem Reserved.fresh (book : Reserved s w t) : Fresh s (t.regs R.node) := by
  have := book.cap
  have h := book.counts
  unfold Counts at h
  split at h <;> unfold Fresh <;> omega

theorem Fresh.range (fresh : Fresh s p) (lay : Layout s) :
    s.regs R.out ≤ p ∧ 524290 ≤ p ∧ p+3 ≤ 1943216 := by
  have := lay.bounds
  have := lay.first
  have := lay.lists
  unfold Fresh at fresh; omega

theorem Fresh.notRoot (fresh : Fresh s p) (inv : Inv addr s f) : ¬ Root addr s p := by
  have := fresh.range inv.layout
  have := inv.layout.bounds
  unfold Fresh at fresh
  intro root
  cases root with
  | unit | head => omega
  | name live => have := inv.names live; omega
  | formula row => unfold Public Row at row; omega
  | list row => unfold Private Row at row; omega

theorem Fresh.apart {q : Nat} (fresh : Fresh s p) (lay : Layout s)
    (old : Public s q ∨ Private s q) : q+3 ≤ p ∨ p+3 ≤ q := by
  have := lay.bounds
  have := lay.lists
  unfold Fresh at fresh
  unfold Public Private Row at old
  omega

theorem Hole.distinct (hole : Hole s w l) (inv : Inv addr s f) (root : Root addr s (s.regs R.a))
    (fresh : Fresh s p) : w.regs R.slot ≠ 5000000 + p := by
  have := inv.layout.heap.1
  have := fresh.range inv.layout
  have ne : s.regs R.a ≠ p := fun eq => fresh.notRoot inv (eq ▸ root)
  have sl := hole.slot
  have := hole.hole
  unfold Slot at sl
  omega

end FormLang.Stage2.LogicParserGuest.Radix
