import FormLang.Stage2.TermHeapRun

/-!
# Extending the immutable prefix

Only local conditions on newly added rows are needed: children in the old
prefix, the non-beta dispatch guard and the actual `free_start` fold. This
also supplies a convenient interface for chaining allocations and for
arbitrary scratch writes, including memo commits and stack saves.
-/
namespace FormLang.Stage2.TermHeap
open TermMemo TermCompact

variable {s u : World} {i n p lift : Nat} {tr : Triple}

theorem Admissible.children (args : Admissible n (.intern tr)) (pair : 2 ≤ tr.tag) :
    Ptr n tr.a ∧ Ptr n tr.b := by
  simpa only [ite_eq_right (Nat.not_lt_of_ge pair)] using args.2

theorem Admissible.valid (args : Admissible n (.intern tr)) : Job.valid n (.intern tr) :=
  fun app => (args.children (by omega)).1

theorem Admissible.free_eq {m v : Mem} (args : Admissible n (.intern tr))
    (eq : ∀ p, Ptr n p → m (p+5) = v (p+5)) : freeWord m tr = freeWord v tr := by
  by_cases pair : 2 ≤ tr.tag
  · obtain ⟨left,right⟩ := args.children pair
    simp only [freeWord, eq _ left, eq _ right]
  · rcases (show tr.tag = 0 ∨ tr.tag = 1 by omega) with h|h <;> simp [freeWord,h]

theorem read_eq (row : Row s tr p) : read s.mem p = tr := by
  rw [read, row.tag, row.a, row.b]

/-- Word-only characterization used for extension and relocation. -/
structure RowOK (m : Mem) (i : Nat) : Prop where
  args : Admissible i (.intern (read m (addr i)))
  safe : m (addr i) = 4 → m (m (addr i+1)) ≠ 3
  cached : CacheAt m (addr i)

theorem Heap.rowOK (heap : Heap s) (hi : i < s.len) : RowOK s.mem i := by
  have ptr : Ptr s.len (addr i) := ⟨i,hi,Nat.lt_of_lt_of_le hi heap.cap,rfl⟩
  refine ⟨⟨heap.tags i hi,?_⟩,heap.safe ptr,heap.cached ptr⟩
  split
  · exact heap.atom i hi ‹_›
  · rename_i pair
    obtain ⟨a,b,ha,hb,ea,eb⟩ := heap.older i hi (Nat.le_of_not_lt pair)
    have cap := heap.cap
    exact ⟨⟨a,ha,by omega,ea⟩,⟨b,hb,by omega,eb⟩⟩

theorem Heap.of_rows (cap : s.len ≤ capacity) (ok : ∀ i, i < s.len → RowOK s.mem i) : Heap s := by
  refine ⟨⟨cap,fun i hi => (ok i hi).args.1,?_,?_⟩,?_,?_⟩
  · intro i hi leaf
    have args := (ok i hi).args.2
    rw [ite_eq_left (show (read s.mem (addr i)).tag < 2 from leaf)] at args
    exact args
  · intro i hi big
    obtain ⟨⟨a,ha,_,ea⟩,⟨b,hb,_,eb⟩⟩ := (ok i hi).args.children big
    exact ⟨a,b,ha,hb,ea,eb⟩
  · rintro _ ⟨i,hi,_,rfl⟩; exact (ok i hi).cached
  · rintro _ ⟨i,hi,_,rfl⟩; exact (ok i hi).safe

theorem Heap.empty (m : Mem) : Heap ⟨0,m⟩ :=
  .of_rows (Nat.zero_le _) fun _ h => False.elim (Nat.not_lt_zero _ h)

private theorem RowOK.old (h : RowOK s.mem i) (hi : i < s.len) (cap : s.len ≤ capacity)
    (grow : Old s u) : RowOK u.mem i := by
  have ptr : Ptr s.len (addr i) := ⟨i,hi,Nat.lt_of_lt_of_le hi cap,rfl⟩
  have same : read u.mem (addr i) = read s.mem (addr i) := by
    rw [read, grow.tag ptr, grow.same _ ptr 1 (by decide), grow.same _ ptr 2 (by decide)]
    rfl
  refine ⟨by rw [same]; exact h.args,?_,?_⟩
  · rw [grow.tag ptr, grow.same _ ptr 1 (by decide)]
    intro app
    have head := (h.args.children (show 2 ≤ s.mem (addr i) by omega)).1
    exact (grow.tag (head.mono (Nat.le_of_lt hi))).symm ▸ h.safe app
  · rw [CacheAt, same, grow.same _ ptr 5 (by decide), h.args.free_eq
      (v := s.mem) (fun _ child => grow.same _ (child.mono (Nat.le_of_lt hi)) 5 (by decide))]
    exact h.cached

theorem Heap.grow (heap : Heap s) (old : Old s u) (cap : u.len ≤ capacity)
    (new : ∀ i, s.len ≤ i → i < u.len → RowOK u.mem i) : Heap u := by
  apply Heap.of_rows cap
  intro i hi
  rcases Nat.lt_or_ge i s.len with older|added
  · exact (heap.rowOK older).old older heap.cap old
  · exact new i added hi

theorem Heap.same (heap : Heap s) (old : Old s u) (size : u.len = s.len) : Heap u :=
  heap.grow old (size ▸ heap.cap) fun _ _ _ => by omega

/-- A completed interner allocation with arbitrary hash, stack and memo
words. The non-redex test on the new row is derived from `route`, not a
promise about the tree returned by a rewrite. -/
theorem Heap.append (heap : Heap s) (old : Old s u) (size : u.len = s.len+1)
    (args : Admissible s.len (.intern tr)) (go : route s.mem lift (.intern tr) = .store)
    (row : Row u tr (addr s.len)) (free : u.mem (addr s.len+5) = freeWord u.mem tr) : Heap u := by
  obtain ⟨i,_,cap,e⟩ := row.ptr
  have := addr_inj.mp e
  apply heap.grow old (by omega)
  intro j lo hi
  have eq : j = s.len := by omega
  subst j
  refine ⟨by rw [read_eq row]; exact args,?_,by rw [CacheAt, read_eq row, free]⟩
  rw [row.tag, row.a]
  intro app
  have ptr := args.valid app
  rw [old.tag ptr]
  intro beta
  simp [route,app,beta] at go

end FormLang.Stage2.TermHeap
