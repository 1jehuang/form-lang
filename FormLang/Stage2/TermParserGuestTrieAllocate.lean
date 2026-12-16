import FormLang.Stage2.TermParserGuestTrie

/-! Preservation under the five stores of `new_child`. The link at `p`
is changed last. The old list at that address becomes the new head's tail. -/
namespace FormLang.Stage2.TermParserGuest
open TermSource (Bytes)

namespace Trie

variable {m : Mem} {a b : Table} {h p c : Nat} {w v : Bytes}

/-- Exact store order. The second store reads memory *after* the first. -/
def allocate (m : Mem) (p h c : Nat) : Mem :=
  let m := Isa.upd m h 0
  let m := Isa.upd m (h+1) (m p)
  let m := Isa.upd m (h+2) c
  let m := Isa.upd m (h+3) 0
  Isa.upd m p h

theorem allocate.out {i} (ne : i ≠ p) (outside : i < h ∨ h + 4 ≤ i) :
    allocate m p h c i = m i := by
  simp only [allocate,Isa.upd,ite_eq_right ne,ite_eq_right (show i ≠ h by omega),
    ite_eq_right (show i ≠ h+1 by omega),ite_eq_right (show i ≠ h+2 by omega),
    ite_eq_right (show i ≠ h+3 by omega)]

private theorem stores (m : Mem) (p h c : Nat) (lt : p < h) :
    allocate m p h c p = h ∧ allocate m p h c h = 0 ∧
    allocate m p h c (h+1) = m p ∧ allocate m p h c (h+2) = c ∧
    allocate m p h c (h+3) = 0 := by
  simp [allocate,Isa.upd,show p ≠ h by omega,show h ≠ p by omega,
    show h+1 ≠ p by omega,show h+2 ≠ p by omega,show h+3 ≠ p by omega]

private structure Added (a b : Table) (w : Bytes) (h : Nat) : Prop where
  addr : ∀ v, b.addr v = if v = w then h else a.addr v
  valid : ∀ v, b.valid v ↔ v = w ∨ a.valid v
  ext : Extends a b

private theorem add (t : Trie m h a) (room : h+4 ≤ 8000000) (miss : a.addr w = 0) :
    ∃ b, Added a b w h := by
  let f : Bytes → Nat := fun v => if v = w then h else a.addr v
  have old {v} (live : a.valid v) : f v = a.addr v := by
    apply ite_eq_right
    intro eq; rw [← eq] at miss; have := a.bounds live; omega
  have bounds : ∀ {v}, v = w ∨ a.valid v → 4700004 ≤ f v ∧ f v + 3 < 8000000 := by
    rintro v (rfl | live)
    · rw [show f v = h from ite_eq_left rfl]; exact ⟨t.base,room⟩
    rw [old live]; exact a.bounds live
  have inj : ∀ {u v}, u = w ∨ a.valid u → v = w ∨ a.valid v → f u = f v → u = v := by
    have ne {v} (live : a.valid v) : f w ≠ f v := by
      rw [show f w = h from ite_eq_left rfl,old live]; have := t.before live; omega
    intro u v x y eq
    rcases x with rfl | hx <;> rcases y with rfl | hy
    · rfl
    · exact (ne hy eq).elim
    · exact (ne hx eq.symm).elim
    · rw [old hx,old hy] at eq; exact a.inj hx hy eq
  exact ⟨{addr := f,valid := fun v => v = w ∨ a.valid v,bounds := bounds,inj := inj},
    fun _ => rfl,fun _ => Iff.rfl,fun live => ⟨.inr live,old live⟩⟩

private theorem Added.old (ins : Added a b w h) (miss : a.addr w = 0) (live : a.addr v ≠ 0) :
    b.addr v = a.addr v := by
  rw [ins.addr,ite_eq_right (fun (eq : v = w) => live (eq ▸ miss))]

private theorem Added.fresh (ins : Added a b w h) : b.addr w = h := by
  rw [ins.addr,ite_eq_left rfl]

private theorem leaf (t : Trie m h a) (miss : a.addr w = 0) (ins : Added a b w h) :
    (fun d => b.addr (w ++ [d])) = (fun _ => 0) := by
  funext d
  rw [ins.addr,ite_eq_right (by simp : w ++ [d] ≠ w)]
  by_cases zero : a.addr (w ++ [d]) = 0
  · exact zero
  exact (t.parent (t.valid zero) miss).elim

private theorem relink (t : Trie m h a) (live : a.addr w ≠ 0)
    (miss : a.addr (w ++ [c]) = 0) (ins : Added a b (w ++ [c]) h) (nz : b.addr v ≠ 0) :
    Siblings (allocate m (a.addr w) h c) (h+4) (allocate m (a.addr w) h c (b.addr v))
      (fun d => b.addr (v ++ [d])) := by
  have parent := t.node live
  obtain ⟨head,child,next,char,_⟩ := stores m (a.addr w) h c (by omega)
  by_cases fresh : v = w ++ [c]
  · rw [fresh,ins.fresh,child,leaf t miss ins]; exact .nil
  rw [ins.addr,ite_eq_right fresh] at nz ⊢
  have old := (t.links nz).frame (m' := allocate m (a.addr w) h c) (h' := h+4) (by omega)
    (fun _ _ bound aligned => allocate.out (by omega) (.inl bound))
  by_cases eq : v = w
  · subst v
    have map : (fun d => b.addr (w ++ [d])) = Isa.upd (fun d => a.addr (w ++ [d])) c h := by
      funext d; simp [ins.addr,Isa.upd]
    rw [map,head]
    rw [← next] at old
    simpa only [char] using Siblings.cons (q := h) t.base (Nat.le_refl _) t.aligned old
  have map : (fun d => b.addr (v ++ [d])) = (fun d => a.addr (v ++ [d])) := by
    funext d
    rw [ins.addr]
    exact ite_eq_right (fun (same : v ++ [d] = w ++ [c]) => eq (List.append_inj_left' same rfl))
  have node := t.node nz
  rw [map,allocate.out (fun same => eq (t.unique nz live same)) (.inl (by omega))]
  exact old

/-- One previously absent edge is inserted and all old identities survive,
including names that are prefixes of the inserted spelling. -/
theorem insert (t : Trie m h a) (room : h+4 ≤ 8000000) (live : a.addr w ≠ 0)
    (miss : a.addr (w ++ [c]) = 0) :
    ∃ b, Trie (allocate m (a.addr w) h c) (h+4) b ∧ Extends a b ∧
      b.valid (w ++ [c]) ∧ b.addr (w ++ [c]) = h ∧
      ∀ v, v ≠ w ++ [c] → b.addr v = a.addr v := by
  obtain ⟨b,ins⟩ := add t room miss
  have parent := t.node live
  have base := t.base
  have aligned := t.aligned
  have root : a.addr [] ≠ 0 := by rw [t.root]; decide
  refine ⟨b,⟨by omega,room,by omega,(ins.old miss root).trans t.root,?_,?_,?_,?_,
    fun nz => relink t live miss ins nz⟩,ins.ext,(ins.valid _).mpr (.inl rfl),ins.fresh,
    fun v ne => (ins.addr v).trans (ite_eq_right ne)⟩
  · intro v nz
    rw [ins.valid]
    by_cases eq : v = w ++ [c]
    · exact .inr (.inl eq)
    rw [ins.addr,ite_eq_right eq] at nz
    exact (t.known nz).imp_right Or.inr
  · intro v ok
    rcases (ins.valid _).mp ok with rfl | old
    · rw [ins.fresh]; exact ⟨Nat.le_refl _,aligned⟩
    rw [(ins.ext old).2]; have := t.before old; omega
  · intro v d ok
    rcases (ins.valid _).mp ok with same | old
    · rw [List.append_inj_left' same rfl,ins.old miss live]; exact live
    rw [ins.old miss (t.parent old)]; exact t.parent old
  · intro v ok
    rcases (ins.valid _).mp ok with rfl | old
    · rw [ins.fresh]; exact (stores m _ _ _ (by omega)).2.2.2.2
    have := t.before old
    rw [(ins.ext old).2,allocate.out (by omega) (.inl (by omega)),t.zero old]

end Trie
end FormLang.Stage2.TermParserGuest
