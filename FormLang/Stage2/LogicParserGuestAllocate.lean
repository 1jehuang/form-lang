import FormLang.Stage2.LogicParserGuestTrie

/-! The stores at `new_name`. Only the last null link is replaced. A new
node is always at the heap frontier, with both links and its eigenvariable
word initialized. In particular `[name+3]` is *not* written here. -/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes)

variable {m : Mem} {f : Names} {h p q c : Nat} {v w : Bytes}

def put (f : Names) (w : Bytes) (p : Nat) : Names := fun v => if v = w then p else f v

theorem put_same : put f w p w = p := ite_eq_left rfl

theorem put_other (ne : v ≠ w) : put f w p v = f v := ite_eq_right ne

theorem put_extends (empty : f w = 0) : Extends f (put f w p) := by
  intro v live; exact put_other (fun eq => live (eq ▸ empty))

def allocate (m : Mem) (p h c : Nat) : Mem :=
  let m := Isa.upd m p h
  let m := Isa.upd (Isa.upd m h c) (h+1) 0
  Isa.upd (Isa.upd m (h+2) 0) (h+4) 0

theorem allocate.out {i} (ne : i ≠ p) (outside : i < h ∨ h + 5 ≤ i) :
    allocate m p h c i = m i := by
  simp only [allocate,Isa.upd,ite_eq_right ne,ite_eq_right (show i ≠ h by omega),
    ite_eq_right (show i ≠ h+1 by omega),ite_eq_right (show i ≠ h+2 by omega),
    ite_eq_right (show i ≠ h+4 by omega)]

theorem allocate.new (m : Mem) (p h c : Nat) (lt : p < h) :
    allocate m p h c p = h ∧ allocate m p h c h = c ∧ allocate m p h c (h+1) = 0 ∧
    allocate m p h c (h+2) = 0 ∧ allocate m p h c (h+4) = 0 := by
  simp [allocate,Isa.upd,show p ≠ h+4 by omega,show p ≠ h+2 by omega,
    show p ≠ h+1 by omega,show p ≠ h by omega]

private theorem Link.split (l : Link (put f w h) v q) :
    Link f v q ∨ q = h+1 ∨ q = h+2 := by
  cases l with
  | root => exact .inl .root
  | @child v live =>
    by_cases eq : v = w
    · rw [eq,put_same]; exact .inr (.inr rfl)
    rw [put_other eq] at live ⊢
    exact .inl (.child live)
  | @next v d live =>
    by_cases eq : d :: v = w
    · rw [eq,put_same]; exact .inr (.inl rfl)
    rw [put_other eq] at live ⊢
    exact .inl (.next live)

private theorem Trie.old (t : Trie m h f) (l : Link f w p) (live : f v ≠ 0) :
    allocate m p h c (f v) = m (f v) ∧ allocate m p h c (f v + 4) = m (f v + 4) := by
  have := l.range t
  have := t.bounds live
  constructor <;> apply allocate.out <;> omega

private theorem Trie.fresh (t : Trie m h f) (v : Bytes) : f v < h := by
  by_cases live : f v = 0
  · have := t.base; omega
  · have := t.bounds live; omega

private theorem Trie.new_sound (t : Trie m h f) (l : Link f w p) (miss : f (c :: w) = 0)
    (r : Link (put f (c :: w) h) v q) (nz : allocate m p h c q ≠ 0) :
    q < allocate m p h c q ∧
      allocate m p h c q = put f (c :: w) h (allocate m p h c (allocate m p h c q) :: v) := by
  obtain ⟨link,head,next,child,_⟩ := allocate.new m p h c (l.range t).1
  rcases r.split with old | rfl | rfl
  · by_cases eq : q = p
    · subst q
      rw [link,head,l.unique t old rfl,put_same]
      exact ⟨(l.range t).1,rfl⟩
    rw [allocate.out eq (.inl (old.range t).1)] at nz ⊢
    obtain ⟨lt,edge⟩ := t.sound old nz
    have live : f (m (m q) :: v) ≠ 0 := edge ▸ nz
    have same := (t.old (c := c) l live).1
    rw [← edge] at same
    rw [same,put_extends (p := h) miss live]
    exact ⟨lt,edge⟩
  · contradiction
  · contradiction

private theorem Trie.new_complete {d : Nat} (t : Trie m h f) (l : Link f w p) (tail : m p = 0)
    (r : Link (put f (c :: w) h) v q) (lt : q < put f (c :: w) h (d :: v)) :
    0 < allocate m p h c q ∧ allocate m p h c q ≤ put f (c :: w) h (d :: v) := by
  have bound : put f (c :: w) h (d :: v) ≤ h := by
    unfold put; split; exact Nat.le_refl _; exact Nat.le_of_lt (t.fresh _)
  obtain old | late := r.split
  · by_cases eq : d :: v = c :: w
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      rw [put_same]
      by_cases same : q = p
      · rw [same,(allocate.new _ _ _ _ (l.range t).1).1]; omega
      have before : q < p := by
        by_cases opposite : q < p
        · exact opposite
        have := l.before t old (by omega); omega
      have pos := old.before t l before
      have edge := (t.sound old (Nat.ne_of_gt pos)).2
      rw [allocate.out same (.inl (old.range t).1)]
      exact ⟨pos, by rw [edge]; exact Nat.le_of_lt (t.fresh _)⟩
    rw [put_other eq] at lt ⊢
    have good := t.complete old lt
    rw [allocate.out (by intro same; rw [same,tail] at good; omega) (.inl (old.range t).1)]
    exact good
  · omega

theorem Trie.allocate (t : Trie m h f) (l : Link f w p) (tail : m p = 0)
    (miss : f (c :: w) = 0) : Trie (allocate m p h c) (h+5) (put f (c :: w) h) := by
  have base := t.base
  have aligned := t.aligned
  have ext : Extends f (put f (c :: w) h) := put_extends miss
  obtain ⟨_,head,_,_,index⟩ := allocate.new m p h c (l.range t).1
  refine ⟨by omega,by omega,t.empty,?_,?_,?_,?_,?_,t.new_sound l miss,t.new_complete l tail⟩
  · intro v live
    by_cases eq : v = c :: w
    · rw [eq,put_same]; omega
    rw [put_other eq] at live ⊢
    have := t.bounds live; omega
  · intro u v live eq
    by_cases a : u = c :: w
    · rw [a,put_same] at eq
      by_cases b : v = c :: w
      · exact a.trans b.symm
      rw [put_other b] at eq; have := t.fresh v; omega
    rw [put_other a] at live eq
    by_cases b : v = c :: w
    · rw [b,put_same] at eq; have := t.fresh u; omega
    rw [put_other b] at eq
    exact t.inj live eq
  · intro d v live
    by_cases eq : d :: v = c :: w
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      rw [put_same]
      rcases l.owner t with empty | ⟨nz,le⟩
      · exact .inl empty
      rw [ext nz]; have := (l.range t).1; exact .inr ⟨nz,by omega⟩
    rw [put_other eq] at live ⊢
    rcases t.parent live with empty | ⟨nz,lt⟩
    · exact .inl empty
    rw [ext nz]; exact .inr ⟨nz,lt⟩
  · intro d v live
    by_cases eq : d :: v = c :: w
    · obtain ⟨rfl,rfl⟩ := List.cons.inj eq; rw [put_same]; exact head
    rw [put_other eq] at live ⊢
    exact (t.old l live).1.trans (t.char live)
  · intro v live
    by_cases eq : v = c :: w
    · rw [eq,put_same]; exact index
    rw [put_other eq] at live ⊢
    exact (t.old l live).2.trans (t.index live)

end FormLang.Stage2.LogicParserGuest
