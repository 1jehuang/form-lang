import FormLang.Stage2.ImportsGuestIntern
import FormLang.Stage2.ProofImports

/-!
# Indexing invariant for the large snapshot

Only the actual source pointers and their framed bytes are kept. Trie
nodes for proper prefixes are permitted. The zero convention for every
unindexed spelling is preserved, even if its node was already allocated.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1 Trie

structure Input (s : St) (files : List File) : Prop where
  large : s.mem 524284 = 524288
  frame : At s.mem 2700000 (ProofImports.frame files)

structure TextAt (m : Mem) (p : Nat) (xs : Cells) : Prop where
  lower : 2700000 ≤ p
  upper : p + xs.length < 4797152
  text : At m p (xs ++ [0])

structure Directory (files : List File) (d : Dict) (h : Nat) (m : Mem) : Prop where
  trie : Inv d h m
  found : ∀ f ∈ files, TextAt m (field d m 3 f.1) f.2
  absent : ∀ x, x ∉ stems files → field d m 3 x = 0

variable {files : List File} {f : File} {d e : Dict} {m n : Mem} {h j p : Nat}
  {xs x : Cells} {s t : St}

theorem TextAt.frame (text : TextAt m p xs)
    (snapshot : ∀ i, 2700000 ≤ i → i < 4797152 → n i = m i) : TextAt n p xs := by
  refine ⟨text.lower,text.upper,At_frame text.text ?_⟩
  intro i lo hi
  have := text.lower; have := text.upper
  rw [List.length_append,List.length_singleton] at hi
  exact snapshot _ (by omega) (by omega)

namespace Directory

theorem init (root : m 5000 = 0) : Directory [] (fun _ => 0) 4800000 m :=
  ⟨.init root,by simp,fun _ _ => rfl⟩

theorem live (db : Directory files d h m) (member : f ∈ files) : d f.1 ≠ 0 :=
  field.live (k := 3) (m := m) (by have := (db.found _ member).lower; omega)

theorem source (db : Directory files d h m) (member : f ∈ files) :
    TextAt m (m (d f.1 + 3)) f.2 := by
  rw [←field.eq (m := m) (k := 3) (db.live member)]
  exact db.found f member

/-- All writes to other work areas, as well as interning a new spelling,
preserve previously indexed files and absence facts. -/
theorem preserve (db : Directory files d h m) (trie : Inv e j n)
    (snapshot : ∀ i, 2700000 ≤ i → i < 4797152 → n i = m i)
    (pointers : field e n 3 = field d m 3) : Directory files e j n := by
  refine ⟨trie,?_,?_⟩
  · intro f mem
    rw [pointers]; exact (db.found _ mem).frame snapshot
  · intro x absent
    rw [pointers]; exact db.absent _ absent

theorem advance (db : Directory files d (s.regs R.heap) s.mem)
    (trie : Inv e (t.regs R.heap) t.mem) (a : Advance d e s t j) :
    Directory files e (t.regs R.heap) t.mem :=
  db.preserve trie (fun _ _ _ => a.same _ (by omega) (by omega)) a.src

theorem frame (db : Directory files d h m) (root : n 5000 = m 5000)
    (high : ∀ i, 2700000 ≤ i → n i = m i) :
    Directory files d h n ∧ field d n 4 = field d m 4 := by
  have fields (k : Nat) : field d n k = field d m k := by
    funext x
    by_cases nz : d x = 0
    · simp [field,nz]
    rw [field.eq nz,field.eq nz,high _ (by have := db.trie.bounds _ nz; omega)]
  exact ⟨db.preserve (db.trie.frame root (fun _ lo _ _ => high _ (by omega)))
    (fun _ lo _ => high _ lo) (fields 3),fields 4⟩

theorem mark (db : Directory files d h m) (nz : d x ≠ 0) (v : Nat) :
    let t := Isa.upd m (d x + 4) v
    Directory files d h t ∧ field d t 4 = fun y => if y = x then v else field d m 4 y := by
  have loc := db.trie.bounds x nz
  refine ⟨db.preserve (db.trie.write nz (.inr rfl) v) (fun _ _ _ => ite_eq_right (by omega)) ?_,?_⟩
  · funext y
    rw [db.trie.toLayout.write nz (.inr rfl) (.inl rfl)]
    simp
  · funext y
    rw [db.trie.toLayout.write nz (.inr rfl) (.inr rfl)]
    simp

theorem insert (db : Directory files d h m) (nz : d f.1 ≠ 0) (new : f.1 ∉ stems files)
    (text : TextAt m p f.2) :
    let t := Isa.upd m (d f.1 + 3) p
    Directory (files ++ [f]) d h t ∧ field d t 4 = field d m 4 := by
  let t := Isa.upd m (d f.1 + 3) p
  have loc := db.trie.bounds _ nz
  have same : ∀ i, 2700000 ≤ i → i < 4797152 → t i = m i := fun _ _ _ => ite_eq_right (by omega)
  have ptr (x : Cells) : field d t 3 x = if x = f.1 then p else field d m 3 x := by
    unfold t
    rw [db.trie.toLayout.write nz (.inl rfl) (.inl rfl)]
    simp
  refine ⟨⟨db.trie.write nz (.inl rfl) p,?_,?_⟩,?_⟩
  · intro g hg
    rw [ptr]
    rcases List.mem_append.mp hg with old | one
    · have ne : g.1 ≠ f.1 := fun eq => new (List.mem_map.mpr ⟨g,old,eq⟩)
      rw [ite_eq_right ne]; exact (db.found _ old).frame same
    · cases List.mem_singleton.mp one
      rw [ite_eq_left rfl]; exact text.frame same
  · intro x missing
    simp only [stems,List.map_append,List.map_singleton,List.mem_append,List.mem_singleton,
      not_or] at missing
    rw [ptr,ite_eq_right missing.2]; exact db.absent x missing.1
  · funext x
    rw [db.trie.toLayout.write nz (.inl rfl) (.inr rfl)]
    simp

end Directory
end FormLang.Stage2.ImportsGuest
