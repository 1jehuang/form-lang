import FormLang.Stage2.LogicParserGuestStreams

/-!
# The physical sibling and child lists of the slot-12 name trie

`f` indexes *reversed* prefixes, so `c :: w` descends one character.
The public token dictionary instead indexes ordinary source spellings.
Allocation is append-only. Within a sibling list addresses strictly grow,
and every not-yet-passed edge bounds the next link from above. This gives
a decreasing measure for the actual search and excludes a false miss,
without assuming unique names, bounded spelling lengths, or fresh RAM.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes)

abbrev Names := Bytes → Nat
abbrev Mem := Nat → Nat

/-- The word at which to read a sibling pointer, not the sibling itself. -/
inductive Link (f : Names) : Bytes → Nat → Prop where
  | root : Link f [] 5000
  | child {w} : f w ≠ 0 → Link f w (f w + 2)
  | next {w c} : f (c :: w) ≠ 0 → Link f w (f (c :: w) + 1)

structure Trie (m : Mem) (h : Nat) (f : Names) : Prop where
  base : 3000000 ≤ h
  aligned : h % 5 = 0
  empty : f [] = 0
  bounds : ∀ {w}, f w ≠ 0 → 3000000 ≤ f w ∧ f w + 5 ≤ h ∧ f w % 5 = 0
  inj : ∀ {w v}, f w ≠ 0 → f w = f v → w = v
  parent : ∀ {c w}, f (c :: w) ≠ 0 → w = [] ∨ f w ≠ 0 ∧ f w + 2 < f (c :: w)
  char : ∀ {c w}, f (c :: w) ≠ 0 → m (f (c :: w)) = c
  index : ∀ {w}, f w ≠ 0 → m (f w + 4) = 0
  sound : ∀ {w p}, Link f w p → m p ≠ 0 → p < m p ∧ m p = f (m (m p) :: w)
  complete : ∀ {w p c}, Link f w p → p < f (c :: w) → 0 < m p ∧ m p ≤ f (c :: w)

variable {m m' : Mem} {f g : Names} {h p q c : Nat} {v w : Bytes}

/-- A growing interner never changes a previously assigned address. -/
def Extends (f g : Names) : Prop := ∀ {w}, f w ≠ 0 → g w = f w

theorem Extends.refl : Extends f f := fun _ => rfl

theorem Extends.trans {k} (l : Extends f g) (r : Extends g k) : Extends f k := by
  intro w live
  rw [r (by rwa [l live]),l live]

theorem Trie.initial (root : m 5000 = 0) : Trie m 3000000 (fun _ => 0) := by
  refine ⟨by decide,by decide,rfl,?_,?_,?_,?_,?_,?_,?_⟩
  · intro _ h; exact (h rfl).elim
  · intro _ _ h; exact (h rfl).elim
  · intro _ _ h; exact (h rfl).elim
  · intro _ _ h; exact (h rfl).elim
  · intro _ h; exact (h rfl).elim
  · intro w p link ne
    cases link with
    | root => contradiction
    | child bad | next bad => exact (bad rfl).elim
  · intro w p c _ lt; exact False.elim (Nat.not_lt_zero _ lt)

theorem Trie.start (t : Trie m h f) (live : f (c :: w) ≠ 0) (l : Link f w p)
    (first : p = 5000 ∨ p = f w + 2) : p < f (c :: w) := by
  rcases first with rfl | rfl
  · have := t.bounds live; omega
  · rcases t.parent live with rfl | ok
    · rw [t.empty]; have := t.bounds live; omega
    · exact ok.2

theorem Link.range (l : Link f w p) (t : Trie m h f) :
    p < h ∧ (p = 5000 ∨ 3000000 ≤ p ∧ (p % 5 = 1 ∨ p % 5 = 2)) := by
  cases l with
  | root => have := t.base; exact ⟨by omega,.inl rfl⟩
  | child live => have := t.bounds live; omega
  | next live => have := t.bounds live; omega

theorem Link.owner (l : Link f w p) (t : Trie m h f) : w = [] ∨ f w ≠ 0 ∧ f w + 2 ≤ p := by
  cases l with
  | root => exact .inl rfl
  | child live => exact .inr ⟨live,by omega⟩
  | next live => exact (t.parent live).imp_right fun ⟨a,b⟩ => ⟨a,by omega⟩

theorem Link.unique (l : Link f w p) (t : Trie m h f) (r : Link f v q) (eq : p = q) : w = v := by
  cases l <;> cases r
  · rfl
  · rename_i live; have := t.bounds live; omega
  · rename_i live; have := t.bounds live; omega
  · rename_i live; have := t.bounds live; omega
  · rename_i a _; exact t.inj a (by omega)
  · rename_i a _ b; have := t.bounds a; have := t.bounds b; omega
  · rename_i live; have := t.bounds live; omega
  · rename_i a b; have := t.bounds a; have := t.bounds b; omega
  · rename_i a _ _; exact (List.cons.inj (t.inj a (Nat.add_right_cancel eq))).2

/-- Every link before another link of the same list is occupied. Hence
there cannot be two distinct null tail pointers for the same parent. -/
theorem Link.before (l : Link f w p) (t : Trie m h f) (r : Link f w q) (lt : p < q) : 0 < m p := by
  cases r with
  | root => have := l.range t; omega
  | child live =>
    rcases l.owner t with rfl | later
    · exact (live t.empty).elim
    · omega
  | @next _ d live =>
    have := l.range t
    have := t.bounds live
    exact (t.complete (c := d) l (by omega)).1

/-- For transport across token writes and keyword stores the addresses
queried by the trie have four distinct forms. No other word is read. -/
theorem Trie.frame (t : Trie m h f)
    (same : ∀ i, (i = 5000 ∨ 3000000 ≤ i ∧ i < h ∧ i % 5 ≠ 3) → m' i = m i) :
    Trie m' h f := by
  have link {w p} (l : Link f w p) : m' p = m p := by have := l.range t; apply same; omega
  have node {w} (live : f w ≠ 0) : m' (f w) = m (f w) := by
    have := t.bounds live; apply same; omega
  refine ⟨t.base,t.aligned,t.empty,t.bounds,t.inj,t.parent,?_,?_,?_,?_⟩
  · intro c w live; exact (node live).trans (t.char live)
  · intro w live; rw [same _ (by have := t.bounds live; omega), t.index live]
  · intro w p l nz
    rw [link l] at nz ⊢
    obtain ⟨lt,edge⟩ := t.sound l nz
    have eq := node (w := m (m p) :: w) (edge ▸ nz)
    rw [← edge] at eq
    rw [eq]; exact ⟨lt,edge⟩
  · intro w p c l lt; rw [link l]; exact t.complete l lt

end FormLang.Stage2.LogicParserGuest
