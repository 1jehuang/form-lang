import FormLang.Stage2.ModuleGuestTrieHeap
import FormLang.Stage2.ImportsGuestAllocate

/-!
The six stores at `allocate` coincide with the imports guest's store
sequence: install the link and initialize words 0 through 4. Here the
cursor advances by *six*, not five. No assumption about word 5 is made.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs
open ImportsGuest.Trie (Dict Mem Extends Parent first Link Chain Children field allocate)

private def insert (d : Dict) (x : Cells) (h : Nat) : Dict := fun y => if y = x then h else d y

variable {d e : Dict} {m : Mem} {x y w cs bs : Cells} {i j h c k last : Nat}

private theorem outside (ne : j ≠ i) (out : j < h ∨ h + 6 ≤ j) :
    allocate m i h c j = m j := by
  simp only [allocate,Isa.upd,ite_eq_right ne,ite_eq_right (show j ≠ h by omega),
    ite_eq_right (show j ≠ h+1 by omega),ite_eq_right (show j ≠ h+2 by omega),
    ite_eq_right (show j ≠ h+3 by omega),ite_eq_right (show j ≠ h+4 by omega)]

private theorem stores (m : Mem) (i h c : Nat) (lt : i < h) :
    allocate m i h c i = h ∧ allocate m i h c h = c ∧
    allocate m i h c (h+1) = 0 ∧ allocate m i h c (h+2) = 0 ∧
    allocate m i h c (h+3) = 0 ∧ allocate m i h c (h+4) = 0 := by
  simp [allocate,Isa.upd,show i ≠ h by omega,show i ≠ h+1 by omega,
    show i ≠ h+2 by omega,show i ≠ h+3 by omega,show i ≠ h+4 by omega]

private theorem inserted : insert d w h w = h := ite_eq_left rfl

private theorem extension (miss : d w = 0) : Extends d (insert d w h) :=
  fun v nz => ite_eq_right (fun (eq : v = w) => nz (eq ▸ miss))

private theorem split_insert (nz : insert d w h y ≠ 0) : y = w ∨ d y ≠ 0 := by
  by_cases eq : y = w
  · exact .inl eq
  · rw [insert,ite_eq_right eq] at nz; exact .inr nz

private theorem old_field (t : Heap d h m) (slot : Link d x i) (miss : d w = 0)
    (read : 3 ≤ k ∧ k ≤ 5) (nz : d y ≠ 0) :
    field (insert d w h) (allocate m i h c) k y = field d m k y := by
  have same := extension (h := h) miss y nz
  rw [field.eq (by rwa [same] : insert d w h y ≠ 0),same,field.eq nz]
  have := t.bounds _ nz
  have := t.aligned _ nz
  have := t.link slot
  exact outside (by omega) (.inl (by omega))

private theorem cleared (t : Heap d h m) (slot : Link d x i) (miss : d w = 0)
    (read : k = 3 ∨ k = 4) :
    field (insert d w h) (allocate m i h c) k = field d m k := by
  funext y
  by_cases fresh : y = w
  · subst y
    have nz : h ≠ 0 := by have := t.floor; omega
    obtain ⟨flag,start⟩ := (stores m i h c (t.link slot).1).2.2.2.2
    rw [field,field,inserted,ite_eq_right nz,ite_eq_left miss]
    rcases read with rfl | rfl <;> assumption
  by_cases nz : d y = 0
  · simp [field,insert,fresh,nz]
  exact old_field t slot miss (by omega) nz

private theorem extend_chain (old : Children d m y j cs) (live : Parent d y)
    (t : Heap d h m) (slot : Link d x i) (zero : m i = 0) (ext : Extends d e)
    (tail : Chain e (allocate m i h c) y last j bs) :
    Chain e (allocate m i h c) y last (first e y) (cs ++ bs) := by
  rw [live.first_eq ext]
  refine old.chain.append live.link ext ?_ ?_ tail
  · intro k link nz
    exact outside (fun eq => nz (eq ▸ zero)) (.inl (t.link link).1)
  · intro v nz
    have := t.bounds _ nz
    have := t.aligned _ nz
    have := t.link slot
    exact outside (by omega) (.inl (by omega))

/-- The new leaf has an empty child chain, the old parent gains one
sibling, and the chains of every other parent keep their old terminator. -/
private theorem relink (t : Heap d h m) (live : Parent d x) (kids : Children d m x i cs)
    (miss : d (x ++ [c]) = 0) (valid : Parent (insert d (x ++ [c]) h) y) :
    ∃ j bs, Children (insert d (x ++ [c]) h) (allocate m i h c) y j bs := by
  obtain ⟨slot,zero⟩ := kids.chain.finish live.link
  obtain ⟨ptr,char,next,child,_⟩ := stores m i h c (t.link slot).1
  have keep := extension (h := h) miss
  by_cases leaf : y = x ++ [c]
  · subst y
    refine ⟨h+2,[],?_,?_⟩
    · rw [first,ite_eq_right (by simp),inserted]; exact .nil child
    · intro b nz
      have parent := t.parent _ _ ((split_insert nz).resolve_left (by simp))
      exact (parent.resolve_left (by simp) miss).elim
  by_cases same : y = x
  · subst y
    refine ⟨h+1,cs ++ [c],extend_chain kids live t slot zero keep ?_,?_⟩
    · refine .cons ?_ ?_ ?_ ?_
      · rw [inserted]; exact ptr
      · rw [inserted]; have := t.floor; omega
      · rw [inserted]; exact char
      · rw [inserted]; exact .nil next
    · intro b nz
      rcases split_insert nz with eq | old
      · exact List.mem_append_right _ (List.append_inj_right' eq rfl ▸ List.mem_singleton_self _)
      · exact List.mem_append_left _ (kids.complete b old)
  have parent : Parent d y := valid.imp_right fun nz => (split_insert nz).resolve_left leaf
  obtain ⟨q,ys,old⟩ := t.links y parent
  obtain ⟨link,null⟩ := old.chain.finish parent.link
  have away : q ≠ i := fun eq => same (t.owner link slot eq)
  have tail : Chain (insert d (x ++ [c]) h) (allocate m i h c) y q q [] :=
    .nil ((outside away (.inl (t.link link).1)).trans null)
  refine ⟨q,ys,by simpa only [List.append_nil] using extend_chain old parent t slot zero keep tail,?_⟩
  intro b nz
  exact old.complete b ((split_insert nz).resolve_left (fun eq => same (List.append_inj_left' eq rfl)))

private theorem new_heap (t : Heap d h m) (live : Parent d x) (kids : Children d m x i cs)
    (miss : d (x ++ [c]) = 0) (room : h + 6 ≤ 8500000) :
    Heap (insert d (x ++ [c]) h) (h+6) (allocate m i h c) := by
  have keep := extension (h := h) miss
  have floor := t.floor
  refine ⟨by omega,room,by have := t.stride; omega,?_,?_,?_,?_,fun _ valid => relink t live kids miss valid⟩
  · intro v nz
    rcases split_insert nz with rfl | old
    · rw [inserted]; exact ⟨floor,Nat.le_refl _⟩
    · rw [keep _ old]; have := t.bounds _ old; omega
  · intro v nz
    rcases split_insert nz with rfl | old
    · rw [inserted]; exact t.stride
    · rw [keep _ old]; exact t.aligned _ old
  · intro v u nz eq
    have live : insert d (x ++ [c]) h u ≠ 0 := eq ▸ nz
    rcases split_insert nz with rfl | a <;> rcases split_insert live with rfl | b
    · rfl
    · rw [inserted,keep _ b] at eq; have := t.bounds _ b; omega
    · rw [inserted,keep _ a] at eq; have := t.bounds _ a; omega
    · rw [keep _ a,keep _ b] at eq; exact t.unique _ _ a eq
  · intro v b nz
    rcases split_insert nz with eq | old
    · rw [List.append_inj_left' eq rfl]; exact live.keep keep
    · exact (t.parent v b old).keep keep

theorem Heap.allocate (t : Heap d h m) (live : Parent d x) (kids : Children d m x i cs)
    (miss : d (x ++ [c]) = 0) (room : h + 6 ≤ 8500000) :
    ∃ e, Heap e (h+6) (allocate m i h c) ∧ Growth d e m (allocate m i h c) ∧ e (x ++ [c]) = h := by
  have slot := (kids.chain.finish live.link).1
  refine ⟨_,new_heap t live kids miss room,⟨extension miss,cleared t slot miss (.inl rfl),
    cleared t slot miss (.inr rfl),fun _ nz => old_field t slot miss (by decide) nz,?_⟩,inserted⟩
  intro a ne out
  have := t.link slot
  have := t.floor
  exact outside (by omega) (by omega)

end FormLang.Stage2.ModuleGuest.Trie
