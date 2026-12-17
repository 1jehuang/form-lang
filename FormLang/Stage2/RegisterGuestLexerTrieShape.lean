import FormLang.Stage2.RegisterGuestTable

/-!
Each present prefix, including the implicit root, has one finite chain of
children. The guest appends a missing child at the last null link. Remember
that link as well as the bytes in traversal order so that an insertion can
reuse all earlier reads. No assertion is made about unallocated memory.
-/
namespace FormLang.Stage2.RegisterGuest.Trie
open NamedParse

def Parent (d : Dict) (x : Bytes) : Prop := x = [] ∨ d x ≠ 0

def first (d : Dict) (x : Bytes) : Nat := if x = [] then 5050 else d x + 2

/-- Only these cells can be the link at which a child of `x` is appended. -/
inductive Slot (d : Dict) : Bytes → Nat → Prop where
  | root : Slot d [] 5050
  | child {x} : d x ≠ 0 → Slot d x (d x + 2)
  | next {x c} : d (x ++ [c]) ≠ 0 → Slot d x (d (x ++ [c]) + 1)

/-- The `next` pointer is at offset 1. The character lives at offset 0. -/
inductive Chain (d : Dict) (m : Nat → Nat) (x : Bytes) (last : Nat) : Nat → Bytes → Prop where
  | nil : m last = 0 → Chain d m x last last []
  | cons {i c cs} : m i = d (x ++ [c]) → d (x ++ [c]) ≠ 0 → m (d (x ++ [c])) = c →
      Chain d m x last (d (x ++ [c]) + 1) cs → Chain d m x last i (c :: cs)

structure Children (d : Dict) (m : Nat → Nat) (x : Bytes) (last : Nat) (cs : Bytes) : Prop where
  chain : Chain d m x last (first d x) cs
  complete : ∀ c, d (x ++ [c]) ≠ 0 → c ∈ cs

structure Inv (d : Dict) (h : Nat) (m : Nat → Nat) : Prop extends Table d h m where
  stride : h % 5 = 0
  parent : ∀ x c, d (x ++ [c]) ≠ 0 → Parent d x
  links : ∀ x, Parent d x → ∃ last cs, Children d m x last cs

variable {d e : Dict} {m n : Nat → Nat} {x y cs bs : Bytes} {i j h last dest : Nat}

theorem Parent.slot (live : Parent d x) : Slot d x (first d x) := by
  unfold first
  split
  · subst x; exact .root
  · rename_i nonempty; exact .child (live.resolve_left nonempty)

theorem Parent.keep (live : Parent d x) (ext : Extends d e) : Parent e x :=
  live.imp_right fun nz => by rw [ext x nz]; exact nz

theorem Parent.first_eq (live : Parent d x) (ext : Extends d e) : first e x = first d x := by
  rcases live with rfl | nz
  · rfl
  · rw [first,first,ext x nz]

theorem Slot.bounds (s : Slot d x i) (t : Table d h m) :
    i < h ∧ (i = 5050 ∨ 2000000 ≤ i ∧ (i % 5 = 1 ∨ i % 5 = 2)) := by
  cases s with
  | root => exact ⟨Nat.lt_of_lt_of_le (by decide) t.floor,.inl rfl⟩
  | child nz => have := t.bounds _ nz; have := t.aligned _ nz; omega
  | next nz => have := t.bounds _ nz; have := t.aligned _ nz; omega

/-- In particular, appending a sibling cannot change another parent's
empty chain. The stride separates child links from sibling links. -/
theorem Slot.owner (s : Slot d x i) (r : Slot d y j) (t : Table d h m) (eq : i = j) : x = y := by
  cases s <;> cases r
  · rfl
  · rename_i nz; have := t.bounds _ nz; omega
  · rename_i nz; have := t.bounds _ nz; omega
  · rename_i nz; have := t.bounds _ nz; omega
  · rename_i a b; exact t.unique _ _ a (Nat.add_right_cancel eq)
  · rename_i a _ b; have := t.aligned _ a; have := t.aligned _ b; omega
  · rename_i nz; have := t.bounds _ nz; omega
  · rename_i a b; have := t.aligned _ a; have := t.aligned _ b; omega
  · rename_i a _ _; exact List.append_inj_left' (t.unique _ _ a (Nat.add_right_cancel eq)) rfl

theorem Chain.finish (chain : Chain d m x last i cs) (head : Slot d x i) :
    Slot d x last ∧ m last = 0 := by
  induction chain with
  | nil zero => exact ⟨head,zero⟩
  | cons _ nz _ _ ih => exact ih (.next nz)

/-- The old traversal followed by an arbitrary new tail. The old terminal
link is deliberately absent from the nonzero-link frame condition. -/
theorem Chain.append (chain : Chain d m x last i cs) (head : Slot d x i) (ext : Extends d e)
    (links : ∀ k, Slot d x k → m k ≠ 0 → n k = m k)
    (chars : ∀ w, d w ≠ 0 → n (d w) = m (d w))
    (tail : Chain e n x dest last bs) : Chain e n x dest i (cs ++ bs) := by
  induction chain with
  | nil => exact tail
  | cons ptr nz char _ ih =>
    refine .cons ?_ ?_ ?_ ?_
    · rw [links _ head (ptr.symm ▸ nz),ptr,ext _ nz]
    · rw [ext _ nz]; exact nz
    · rw [ext _ nz,chars _ nz,char]
    · rw [ext _ nz]; exact ih (.next nz)

theorem Inv.init (root : m 5050 = 0) : Inv (fun _ => 0) 2000000 m := by
  have empty : Table (fun _ => 0) 2000000 m :=
    ⟨Nat.le_refl _,fun _ nz => (nz rfl).elim,fun _ nz => (nz rfl).elim,
      fun _ _ nz => (nz rfl).elim,fun _ nz => (nz rfl).elim⟩
  refine ⟨empty,by decide,fun _ _ nz => (nz rfl).elim,?_⟩
  rintro x (rfl | nz)
  · exact ⟨5050,[],.nil root,fun _ nz => (nz rfl).elim⟩
  · exact (nz rfl).elim

theorem Inv.frame (t : Inv d h m) (root : n 5050 = m 5050)
    (heap : ∀ k, 2000000 ≤ k → k < h → n k = m k) : Inv d h n := by
  have same {x i} (s : Slot d x i) : n i = m i := by
    obtain ⟨hi,rfl | ⟨lo,_⟩⟩ := s.bounds t.toTable
    · exact root
    · exact heap _ lo hi
  have clear : ∀ w, d w ≠ 0 → n (d w + 3) = 0 ∧ n (d w + 4) = 0 := by
    intro w nz
    have := t.bounds w nz
    rw [heap _ (by omega) (by omega),heap _ (by omega) (by omega)]
    exact t.clear w nz
  refine ⟨{t.toTable with clear},t.stride,t.parent,?_⟩
  intro w live
  obtain ⟨q,cs,kids⟩ := t.links w live
  obtain ⟨slot,zero⟩ := kids.chain.finish live.slot
  have tail : Chain d n w q q [] := .nil ((same slot).trans zero)
  have old := kids.chain.append live.slot (.refl d) (fun _ s _ => same s)
    (fun v nz => heap _ (t.bounds v nz).1 (by have := t.bounds v nz; omega)) tail
  exact ⟨q,cs,by simpa only [List.append_nil] using old,kids.complete⟩

end FormLang.Stage2.RegisterGuest.Trie
