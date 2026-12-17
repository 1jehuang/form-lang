import FormLang.Stage2.ImportsGuestTrie

/-! The six actual stores at `allocate` append one child. The old pointer
and mark maps survive allocation, even when a proper prefix names a file. -/
namespace FormLang.Stage2.ImportsGuest.Trie
open ProofJobs

def allocate (m : Nat → Nat) (i h c : Nat) : Nat → Nat :=
  let m := Isa.upd m i h
  let m := Isa.upd m h c
  let m := Isa.upd m (h+1) 0
  let m := Isa.upd m (h+2) 0
  let m := Isa.upd m (h+3) 0
  Isa.upd m (h+4) 0

private def add (d : Dict) (w : Cells) (h : Nat) : Dict := fun v => if v = w then h else d v

variable {d e : Dict} {m : Nat → Nat} {x y w v cs bs : Cells} {i j h c last : Nat}

private theorem allocate.out (ne : j ≠ i) (before : j < h) : allocate m i h c j = m j := by
  simp only [allocate,Isa.upd,ite_eq_right ne,ite_eq_right (show j ≠ h by omega),
    ite_eq_right (show j ≠ h+1 by omega),ite_eq_right (show j ≠ h+2 by omega),
    ite_eq_right (show j ≠ h+3 by omega),ite_eq_right (show j ≠ h+4 by omega)]

private theorem stores (m : Nat → Nat) (i h c : Nat) (lt : i < h) :
    allocate m i h c i = h ∧ allocate m i h c h = c ∧
    allocate m i h c (h+1) = 0 ∧ allocate m i h c (h+2) = 0 ∧
    allocate m i h c (h+3) = 0 ∧ allocate m i h c (h+4) = 0 := by
  simp [allocate,Isa.upd,show i ≠ h by omega,show i ≠ h+1 by omega,
    show i ≠ h+2 by omega,show i ≠ h+3 by omega,show i ≠ h+4 by omega]

private theorem add.fresh : add d w h w = h := ite_eq_left rfl

private theorem add.ext (miss : d w = 0) : Extends d (add d w h) :=
  fun v nz => ite_eq_right (fun (eq : v = w) => nz (eq ▸ miss))

private theorem add.cases (nz : add d w h v ≠ 0) : v = w ∨ d v ≠ 0 := by
  by_cases eq : v = w
  · exact .inl eq
  · rw [add,ite_eq_right eq] at nz; exact .inr nz

private theorem Inv.addLayout (t : Inv d h m) (live : Parent d x) (miss : d (x ++ [c]) = 0) :
    Layout (add d (x ++ [c]) h) (h+5) := by
  have keep := add.ext (h := h) miss
  have floor := t.floor
  refine ⟨by omega,by have := t.stride; omega,?_,?_,?_,?_⟩
  · intro v nz
    rcases add.cases nz with rfl | old
    · rw [add.fresh]; exact ⟨floor,Nat.le_refl _⟩
    · rw [keep _ old]; have := t.bounds _ old; omega
  · intro v nz
    rcases add.cases nz with rfl | old
    · rw [add.fresh]; exact t.stride
    · rw [keep _ old]; exact t.aligned _ old
  · intro v u nz eq
    have live : add d (x ++ [c]) h u ≠ 0 := eq ▸ nz
    rcases add.cases nz with rfl | a <;> rcases add.cases live with rfl | b
    · rfl
    · rw [add.fresh,keep _ b] at eq; have := t.bounds _ b; omega
    · rw [add.fresh,keep _ a] at eq; have := t.bounds _ a; omega
    · rw [keep _ a,keep _ b] at eq; exact t.unique _ _ a eq
  · intro v b nz
    rcases add.cases nz with eq | old
    · rw [List.append_inj_left' eq rfl]; exact live.keep keep
    · exact (t.parent v b old).keep keep

/-- The new node is cleared, and neither the old payloads nor pointers to
old nodes are changed. This also covers allocating a prefix and interning
a name missing from the indexed snapshot. -/
private theorem Inv.fields (t : Inv d h m) (link : Link d x i) (miss : d w = 0)
    (k : Nat) (slot : k = 3 ∨ k = 4) :
    field (add d w h) (allocate m i h c) k = field d m k := by
  have whereAt := link.bounds t.toLayout
  funext v
  by_cases fresh : v = w
  · subst v
    have nonzero : h ≠ 0 := by have := t.floor; omega
    obtain ⟨src,mark⟩ := (stores m i h c whereAt.1).2.2.2.2
    rw [field,field,add.fresh,ite_eq_right nonzero,ite_eq_left miss]
    rcases slot with rfl | rfl <;> assumption
  rw [field,field,add,ite_eq_right fresh]
  split
  · rfl
  · rename_i nz
    have := t.aligned _ nz
    have := t.bounds _ nz
    exact allocate.out (by omega) (by omega)

/-- Old nonzero links and all characters still read the same way. -/
private theorem Children.append (old : Children d m y j cs) (live : Parent d y)
    (t : Inv d h m) (slot : Link d x i) (zero : m i = 0) (ext : Extends d e)
    (tail : Chain e (allocate m i h c) y last j bs) :
    Chain e (allocate m i h c) y last (first e y) (cs ++ bs) := by
  rw [live.first_eq ext]
  refine old.chain.append live.link ext ?_ ?_ tail
  · intro k link nz
    exact allocate.out (fun eq => nz (eq ▸ zero)) (link.bounds t.toLayout).1
  · intro v nz
    have := t.bounds _ nz
    have := t.aligned _ nz
    have := slot.bounds t.toLayout
    exact allocate.out (by omega) (by omega)

private theorem Inv.relink (t : Inv d h m) (live : Parent d x) (kids : Children d m x i cs)
    (miss : d (x ++ [c]) = 0) (valid : Parent (add d (x ++ [c]) h) y) :
    ∃ j bs, Children (add d (x ++ [c]) h) (allocate m i h c) y j bs := by
  obtain ⟨slot,zero⟩ := kids.chain.finish live.link
  obtain ⟨ptr,char,next,child,_⟩ := stores m i h c (slot.bounds t.toLayout).1
  have keep := add.ext (h := h) miss
  by_cases leaf : y = x ++ [c]
  · subst y
    refine ⟨h+2,[],?_,?_⟩
    · rw [first,ite_eq_right (by simp),add.fresh]; exact .nil child
    · intro b nz
      have parent := t.parent _ _ ((add.cases nz).resolve_left (by simp))
      exact (parent.resolve_left (by simp) miss).elim
  by_cases same : y = x
  · subst y
    refine ⟨h+1,cs ++ [c],kids.append live t slot zero keep ?_,?_⟩
    · refine .cons ?_ ?_ ?_ ?_
      · rw [add.fresh]; exact ptr
      · rw [add.fresh]; have := t.floor; omega
      · rw [add.fresh]; exact char
      · rw [add.fresh]; exact .nil next
    · intro b nz
      rcases add.cases nz with eq | old
      · exact List.mem_append_right _ (List.append_inj_right' eq rfl ▸ List.mem_singleton_self _)
      · exact List.mem_append_left _ (kids.complete b old)
  have parent : Parent d y := valid.imp_right fun nz => (add.cases nz).resolve_left leaf
  obtain ⟨q,ys,old⟩ := t.links y parent
  obtain ⟨link,null⟩ := old.chain.finish parent.link
  have away : q ≠ i := fun eq => same (link.owner slot t.toLayout eq)
  have tail : Chain (add d (x ++ [c]) h) (allocate m i h c) y q q [] :=
    .nil ((allocate.out away (link.bounds t.toLayout).1).trans null)
  refine ⟨q,ys,by simpa only [List.append_nil] using old.append parent t slot zero keep tail,?_⟩
  intro b nz
  exact old.complete b ((add.cases nz).resolve_left (fun eq => same (List.append_inj_left' eq rfl)))

/-- Fresh insertion at the final null link of the actual chain. -/
theorem Inv.insert (t : Inv d h m) (live : Parent d x) (kids : Children d m x i cs)
    (miss : d (x ++ [c]) = 0) :
    ∃ e, Inv e (h+5) (allocate m i h c) ∧ Extends d e ∧ e (x ++ [c]) = h ∧
      field e (allocate m i h c) 3 = field d m 3 ∧ field e (allocate m i h c) 4 = field d m 4 ∧
      ∀ k, k < 4800000 → k ≠ 5000 → allocate m i h c k = m k := by
  have link := (kids.chain.finish live.link).1
  refine ⟨_,⟨t.addLayout live miss,fun _ valid => t.relink live kids miss valid⟩,
    add.ext miss,add.fresh,t.fields link miss 3 (.inl rfl),t.fields link miss 4 (.inr rfl),?_⟩
  intro k low ne
  have := link.bounds t.toLayout
  have := t.floor
  exact allocate.out (by omega) (by omega)

end FormLang.Stage2.ImportsGuest.Trie
