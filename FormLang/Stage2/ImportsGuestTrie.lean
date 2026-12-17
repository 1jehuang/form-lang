import FormLang.Stage2.ImportsGuestRun
import FormLang.Stage2.ProofImportsScan
import FormLang.Stage1.Run

/-!
# The five-word trie in `imports.form`

The dictionary names physical nodes, including proper prefixes. Each list
of siblings ends at an owned null link. Unlike the lexer trie, source
pointers and DFS marks are live during insertion, so the shape invariant
only reads the first three cells. The two payload maps are defined from
actual memory, with absence represented by zero.
-/
namespace FormLang.Stage2.ImportsGuest.Trie
open ProofJobs

abbrev Dict := Cells → Nat
abbrev Mem := Nat → Nat

def Extends (d e : Dict) := ∀ x, d x ≠ 0 → e x = d x

def field (d : Dict) (m : Mem) (k : Nat) (x : Cells) : Nat :=
  if d x = 0 then 0 else m (d x + k)

def Parent (d : Dict) (x : Cells) : Prop := x = [] ∨ d x ≠ 0

def first (d : Dict) (x : Cells) : Nat := if x = [] then 5000 else d x + 2

inductive Link (d : Dict) : Cells → Nat → Prop where
  | root : Link d [] 5000
  | child {x} : d x ≠ 0 → Link d x (d x + 2)
  | next {x c} : d (x ++ [c]) ≠ 0 → Link d x (d (x ++ [c]) + 1)

/-- A concrete read sequence, starting at the given link and ending at
`last`. Keeping the zero read explicit is essential when a name is new. -/
inductive Chain (d : Dict) (m : Mem) (x : Cells) (last : Nat) : Nat → Cells → Prop where
  | nil : m last = 0 → Chain d m x last last []
  | cons {i c cs} : m i = d (x ++ [c]) → d (x ++ [c]) ≠ 0 → m (d (x ++ [c])) = c →
      Chain d m x last (d (x ++ [c]) + 1) cs → Chain d m x last i (c :: cs)

structure Children (d : Dict) (m : Mem) (x : Cells) (last : Nat) (cs : Cells) : Prop where
  chain : Chain d m x last (first d x) cs
  complete : ∀ c, d (x ++ [c]) ≠ 0 → c ∈ cs

structure Layout (d : Dict) (h : Nat) : Prop where
  floor : 4800000 ≤ h
  stride : h % 5 = 0
  bounds : ∀ x, d x ≠ 0 → 4800000 ≤ d x ∧ d x + 5 ≤ h
  aligned : ∀ x, d x ≠ 0 → d x % 5 = 0
  unique : ∀ x y, d x ≠ 0 → d x = d y → x = y
  parent : ∀ x c, d (x ++ [c]) ≠ 0 → Parent d x

structure Inv (d : Dict) (h : Nat) (m : Mem) : Prop extends Layout d h where
  links : ∀ x, Parent d x → ∃ last cs, Children d m x last cs

variable {d e f : Dict} {m n : Mem} {x y cs bs : Cells} {i j h last dest k : Nat}

theorem Extends.refl (d : Dict) : Extends d d := fun _ _ => rfl

theorem Extends.trans (a : Extends d e) (b : Extends e f) : Extends d f :=
  fun x nz => (b x (by rwa [a x nz])).trans (a x nz)

theorem field.eq (nz : d x ≠ 0) : field d m k x = m (d x + k) := ite_eq_right nz

theorem field.live (nonzero : field d m k x ≠ 0) : d x ≠ 0 :=
  fun zero => nonzero (ite_eq_left zero)

theorem Parent.link (live : Parent d x) : Link d x (first d x) := by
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

theorem Link.bounds (s : Link d x i) (t : Layout d h) :
    i < h ∧ (i = 5000 ∨ 4800000 ≤ i ∧ (i % 5 = 1 ∨ i % 5 = 2)) := by
  cases s with
  | root => exact ⟨Nat.lt_of_lt_of_le (by decide) t.floor,.inl rfl⟩
  | child nz => have := t.bounds _ nz; have := t.aligned _ nz; omega
  | next nz => have := t.bounds _ nz; have := t.aligned _ nz; omega

/-- The two kinds of links have distinct residues modulo the node stride. -/
theorem Link.owner (s : Link d x i) (r : Link d y j) (t : Layout d h) (eq : i = j) : x = y := by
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

theorem Chain.finish (chain : Chain d m x last i cs) (head : Link d x i) :
    Link d x last ∧ m last = 0 := by
  induction chain with
  | nil zero => exact ⟨head,zero⟩
  | cons _ nz _ _ ih => exact ih (.next nz)

theorem Chain.append (chain : Chain d m x last i cs) (head : Link d x i) (ext : Extends d e)
    (links : ∀ k, Link d x k → m k ≠ 0 → n k = m k)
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

theorem Inv.init (root : m 5000 = 0) : Inv (fun _ => 0) 4800000 m := by
  refine ⟨⟨Nat.le_refl _,by decide,fun _ nz => (nz rfl).elim,fun _ nz => (nz rfl).elim,
    fun _ _ nz => (nz rfl).elim,fun _ _ nz => (nz rfl).elim⟩,?_⟩
  rintro x (rfl | nz)
  · exact ⟨5000,[],.nil root,fun _ nz => (nz rfl).elim⟩
  · exact (nz rfl).elim

theorem Inv.frame (t : Inv d h m) (root : n 5000 = m 5000)
    (heap : ∀ k, 4800000 ≤ k → k < h → k % 5 < 3 → n k = m k) : Inv d h n := by
  have same {x i} (s : Link d x i) : n i = m i := by
    obtain ⟨hi,rfl | ⟨lo,res⟩⟩ := s.bounds t.toLayout
    · exact root
    · exact heap _ lo hi (by omega)
  refine ⟨t.toLayout,?_⟩
  intro w live
  obtain ⟨q,cs,kids⟩ := t.links w live
  obtain ⟨link,zero⟩ := kids.chain.finish live.link
  have tail : Chain d n w q q [] := .nil ((same link).trans zero)
  have old := kids.chain.append live.link (.refl d) (fun _ s _ => same s)
    (fun v nz => heap _ (t.bounds v nz).1 (by have := t.bounds v nz; omega)
      (by rw [t.aligned v nz]; decide)) tail
  exact ⟨q,cs,by simpa only [List.append_nil] using old,kids.complete⟩

theorem Inv.write (t : Inv d h m) (nz : d x ≠ 0) (slot : k = 3 ∨ k = 4) (v : Nat) :
    Inv d h (Isa.upd m (d x + k) v) := by
  have := t.bounds x nz
  have := t.aligned x nz
  exact t.frame (ite_eq_right (by omega)) (fun _ _ _ _ => ite_eq_right (by omega))

/-- A payload update has no effect on any other node or field. -/
theorem Layout.write (t : Layout d h) (nz : d x ≠ 0) (slot : k = 3 ∨ k = 4)
    (read : j = 3 ∨ j = 4) (v : Nat) (y : Cells) :
    field d (Isa.upd m (d x + k) v) j y =
      if y = x ∧ j = k then v else field d m j y := by
  by_cases matchKey : y = x ∧ j = k
  · obtain ⟨rfl,rfl⟩ := matchKey
    rw [field.eq nz,ite_eq_left ⟨rfl,rfl⟩]; exact ite_eq_left rfl
  rw [ite_eq_right matchKey]
  by_cases present : d y = 0
  · simp [field,present]
  rw [field.eq present,field.eq present]
  apply ite_eq_right
  intro eq
  have := t.aligned _ nz
  have := t.aligned _ present
  exact matchKey ⟨t.unique _ _ present (by omega),by omega⟩

end FormLang.Stage2.ImportsGuest.Trie
