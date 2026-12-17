import FormLang.Stage2.ModuleGuestRun
import FormLang.Stage2.ModuleGuestContract
import FormLang.Stage2.ImportsGuestTrie

/-!
# Six-word nodes of the module splitter

The two splitters use the same null-terminated, linked sibling lists. We
reuse the stride-independent `Dict`, `Link`, `Chain` and `Children` of the
imports proof, not its heap layout or execution. Here nodes start at
3700000, end before the input and have three payload cells. Only the first
three words participate in the shape invariant.
-/
namespace FormLang.Stage2.ModuleGuest.Trie
open ProofJobs
open ImportsGuest.Trie (Dict Mem Extends Parent first Link Chain Children field)

structure Heap (d : Dict) (h : Nat) (m : Mem) : Prop where
  floor : 3700000 ≤ h
  ceiling : h ≤ 8500000
  stride : (h + 2) % 6 = 0
  bounds : ∀ x, d x ≠ 0 → 3700000 ≤ d x ∧ d x + 6 ≤ h
  aligned : ∀ x, d x ≠ 0 → (d x + 2) % 6 = 0
  unique : ∀ x y, d x ≠ 0 → d x = d y → x = y
  parent : ∀ x c, d (x ++ [c]) ≠ 0 → Parent d x
  links : ∀ x, Parent d x → ∃ last cs, Children d m x last cs

/-- Allocation preserves the declaration and goal-start maps. The final
word, skipped by `allocate`, is preserved only at already existing nodes. -/
structure Growth (d e : Dict) (m n : Mem) : Prop where
  keep : Extends d e
  flags : field e n 3 = field d m 3
  starts : field e n 4 = field d m 4
  ends : ∀ x, d x ≠ 0 → field e n 5 x = field d m 5 x
  frame : ∀ a, a ≠ 5000 → (a < 3700000 ∨ 8500000 ≤ a) → n a = m a

variable {d e f : Dict} {m n o : Mem} {x y cs : Cells} {i j h k c : Nat}

theorem Growth.refl (d : Dict) (m : Mem) : Growth d d m m :=
  ⟨.refl _,rfl,rfl,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Growth.trans (a : Growth d e m n) (b : Growth e f n o) : Growth d f m o :=
  ⟨a.keep.trans b.keep,b.flags.trans a.flags,b.starts.trans a.starts,
    fun x nz => (b.ends x (by rwa [a.keep x nz])).trans (a.ends x nz),
    fun i ne out => (b.frame i ne out).trans (a.frame i ne out)⟩

theorem Heap.init (root : m 5000 = 0) : Heap (fun _ => 0) 3700000 m := by
  refine ⟨Nat.le_refl _,by decide,by decide,fun _ nz => (nz rfl).elim,
    fun _ nz => (nz rfl).elim,fun _ _ nz => (nz rfl).elim,fun _ _ nz => (nz rfl).elim,?_⟩
  rintro x (rfl | nz)
  · exact ⟨5000,[],.nil root,fun _ nz => (nz rfl).elim⟩
  · exact (nz rfl).elim

theorem Heap.prefix (t : Heap d h m) (nz : d (x ++ c :: cs) ≠ 0) : d (x ++ [c]) ≠ 0 := by
  induction cs generalizing x c with
  | nil => exact nz
  | cons b bs ih =>
    have full : d ((x ++ [c]) ++ b :: bs) ≠ 0 := by simpa using nz
    exact (t.parent _ _ (ih full)).resolve_left (by simp)

theorem Heap.link (t : Heap d h m) (s : Link d x i) :
    i < h ∧ (i = 5000 ∨ 3700000 ≤ i ∧ ((i+2) % 6 = 1 ∨ (i+2) % 6 = 2)) := by
  cases s with
  | root => exact ⟨Nat.lt_of_lt_of_le (by decide) t.floor,.inl rfl⟩
  | child nz => have := t.bounds _ nz; have := t.aligned _ nz; omega
  | next nz => have := t.bounds _ nz; have := t.aligned _ nz; omega

/-- A terminal null link belongs to exactly one parent. -/
theorem Heap.owner (t : Heap d h m) (s : Link d x i) (r : Link d y j) (eq : i = j) : x = y := by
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

theorem Heap.frame (t : Heap d h m) (root : n 5000 = m 5000)
    (nodes : ∀ k, 3700000 ≤ k → k < h → (k+2) % 6 < 3 → n k = m k) : Heap d h n := by
  have same {x i} (s : Link d x i) : n i = m i := by
    obtain ⟨hi,rfl | ⟨lo,res⟩⟩ := t.link s
    · exact root
    · exact nodes _ lo hi (by omega)
  refine ⟨t.floor,t.ceiling,t.stride,t.bounds,t.aligned,t.unique,t.parent,?_⟩
  intro w live
  obtain ⟨q,bs,kids⟩ := t.links w live
  obtain ⟨link,zero⟩ := kids.chain.finish live.link
  have tail : Chain d n w q q [] := .nil ((same link).trans zero)
  have kept := kids.chain.append live.link (.refl d) (fun _ s _ => same s)
    (fun v nz => nodes _ (t.bounds v nz).1 (by have := t.bounds v nz; omega)
      (by rw [t.aligned v nz]; decide)) tail
  exact ⟨q,bs,by simpa only [List.append_nil] using kept,kids.complete⟩

theorem Heap.write (t : Heap d h m) (nz : d x ≠ 0) (slot : 3 ≤ k ∧ k ≤ 5) (v : Nat) :
    Heap d h (Isa.upd m (d x + k) v) := by
  have := t.bounds x nz
  have := t.aligned x nz
  exact t.frame (ite_eq_right (by omega)) (fun _ _ _ _ => ite_eq_right (by omega))

theorem Heap.write_field (t : Heap d h m) (nz : d x ≠ 0) (slot : 3 ≤ k ∧ k ≤ 5)
    (read : 3 ≤ j ∧ j ≤ 5) (v : Nat) (y : Cells) :
    field d (Isa.upd m (d x + k) v) j y =
      if y = x ∧ j = k then v else field d m j y := by
  by_cases hit : y = x ∧ j = k
  · obtain ⟨rfl,rfl⟩ := hit
    rw [field.eq nz,ite_eq_left ⟨rfl,rfl⟩]; exact ite_eq_left rfl
  rw [ite_eq_right hit]
  by_cases present : d y = 0
  · simp [field,present]
  rw [field.eq present,field.eq present]
  apply ite_eq_right
  intro eq
  have := t.aligned _ nz
  have := t.aligned _ present
  exact hit ⟨t.unique _ _ present (by omega),by omega⟩

end FormLang.Stage2.ModuleGuest.Trie
