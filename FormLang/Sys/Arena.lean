import FormLang.Sys.Sep

/-!
# Arenas and pointer-linked trees in separation logic

* `cells a vs`: consecutive words `a, a+1, …` hold `vs`. `block a n`: `n`
  owned words with unknown contents.
* `cells_append` / `block_split`: a block splits into two adjacent blocks.
* `arena a k := HP ↦ a ∗ block a k`: the bump allocator's free region is owned.
  `alloc_arena`: `alloc n` (with `n ≤ k`) hands out a fresh `block a n`
  disjoint from the rest of the arena and from any frame `R`, at exact cost
  `mk 5 1 1 0 0`.
* `tree t p`: binary tree `t` laid out as 3-word nodes `[val, left, right]`,
  null = 0. `tree_null`, `tree_node_read`, `getLeft_spec`, `setVal_tree`.
-/

set_option linter.deprecated false

namespace FormLang.Sys.Arena
open Isa Sys FormLang.Sys.Sep

/-! ## Blocks -/

def cells : Nat → List Nat → Assn
  | _, [] => emp
  | a, v :: vs => (a ↦ v) ∗ cells (a + 1) vs

def block (a n : Nat) : Assn := fun h => ∃ vs : List Nat, vs.length = n ∧ cells a vs h

theorem cells_append (a : Nat) (xs ys : List Nat) :
    cells a (xs ++ ys) ⊢ₛ (cells a xs ∗ cells (a + xs.length) ys) := by
  induction xs generalizing a with
  | nil => intro h hh; simp only [List.nil_append, List.length_nil, Nat.add_zero] at hh ⊢; exact emp_sep_intro hh
  | cons x xs ih =>
    intro h hh
    simp only [List.cons_append, cells] at hh
    have := sep_mono (fun h a => a) (ih (a + 1)) h hh
    have := sep_assoc' _ _ _ h this
    simpa [cells, Nat.add_assoc, Nat.add_comm 1] using this
where
  emp_sep_intro {A : Assn} {h : Heap} (hh : A h) : (emp ∗ A) h :=
    ⟨Heap.empty, h, Heap.disj_empty h, (Heap.union_empty_left h).symm, rfl, hh⟩

theorem block_split (a n m : Nat) : block a (n + m) ⊢ₛ (block a n ∗ block (a + n) m) := by
  rintro h ⟨vs, hl, hv⟩
  have e : vs = vs.take n ++ vs.drop n := (List.take_append_drop n vs).symm
  rw [e] at hv
  obtain ⟨h1, h2, d, rfl, c1, c2⟩ := cells_append a _ _ h hv
  have ln : (vs.take n).length = n := by simp; omega
  exact ⟨h1, h2, d, rfl, ⟨_, ln, c1⟩, ⟨_, by simp; omega, ln ▸ c2⟩⟩

/-! ## Arena allocation -/

def arena (a k : Nat) : Assn := (Alloc.HP ↦ a) ∗ block a k

/-- **Arena allocation.** From `arena a k ∗ R` and `n ≤ k`, `alloc n` returns
`a` in register 17 and leaves `arena (a+n) (k-n) ∗ block a n ∗ R`: the new block
is owned, disjoint from the remaining arena and from the frame. -/
theorem alloc_arena (n a k : Nat) (hn : n ≤ k) (R : Assn) (st : MSt)
    (m : Models st.mem (arena a k ∗ R)) :
    let st' := srun (gen (Alloc.alloc n)) st
    st'.regs 17 = a ∧ Models st'.mem (arena (a + n) (k - n) ∗ block a n ∗ R) ∧
    Steps (compile (gen (Alloc.alloc n))) 0 st (compile (gen (Alloc.alloc n))).length st'
      (mk 5 1 1 0 0) := by
  have m' := models_mono (sep_assoc _ _ _) m
  obtain ⟨h17, m2⟩ := alloc_sep n a _ st m'
  refine ⟨h17, ?_, (Alloc.alloc_spec n st).2.2.2⟩
  refine models_mono ?_ m2
  intro h hh
  -- HP ↦ a+n ∗ (block a k ∗ R)  ⟶  (HP ↦ a+n ∗ block (a+n) (k-n)) ∗ block a n ∗ R
  have k' : k = n + (k - n) := by omega
  have hh := sep_mono (fun h x => x) (sep_mono (fun h x => k' ▸ x |> block_split a n (k - n) h)
    (fun h x => x)) h hh
  -- HP ∗ ((B1 ∗ B2) ∗ R)
  have hh := sep_mono (fun h x => x) (sep_assoc _ _ _) h hh
  -- HP ∗ (B1 ∗ (B2 ∗ R)) → HP ∗ (B2 ∗ (B1 ∗ R))
  have hh := sep_mono (fun h x => x) (fun h x =>
    sep_assoc _ _ _ h (sep_mono (sep_comm _ _) (fun h x => x) h (sep_assoc' _ _ _ h x))) h hh
  exact sep_assoc' _ _ _ h hh

/-! ## Trees -/

inductive Tree where
  | leaf
  | node (l : Tree) (v : Nat) (r : Tree)

/-- `tree t p`: `t` laid out at `p` as `[val, left, right]` nodes, null = 0. -/
def tree : Tree → Nat → Assn
  | .leaf, p => lift (p = 0)
  | .node l v r, p => fun h => p ≠ 0 ∧ ∃ pl pr,
      ((p ↦ v) ∗ (p + 1 ↦ pl) ∗ (p + 2 ↦ pr) ∗ tree l pl ∗ tree r pr) h

theorem tree_null {t : Tree} {h : Heap} (ht : tree t 0 h) : t = .leaf := by
  cases t with
  | leaf => rfl
  | node => exact absurd rfl ht.1

/-- Shift a cell to the front of a separating conjunction. -/
theorem focus2 (A B C : Assn) : (A ∗ B ∗ C) ⊢ₛ (B ∗ A ∗ C) := fun h x =>
  sep_assoc _ _ _ h (sep_mono (sep_comm _ _) (fun h x => x) h (sep_assoc' _ _ _ h x))

/-- **Node read.** A modelled node at `p` exposes its value and both child
pointers, and its subtrees stay modelled with the frame. -/
theorem tree_node_read {mem} {l r : Tree} {v p : Nat} {R : Assn}
    (m : Models mem (tree (.node l v r) p ∗ R)) :
    p ≠ 0 ∧ mem p = v ∧ ∃ pl pr, mem (p + 1) = pl ∧ mem (p + 2) = pr ∧
      Models mem ((tree l pl ∗ tree r pr) ∗ R) := by
  obtain ⟨h, ⟨h1, h2, d, rfl, ⟨hp, pl, pr, hn⟩, hr⟩, s⟩ := m
  have M : Models mem (((p ↦ v) ∗ (p + 1 ↦ pl) ∗ (p + 2 ↦ pr) ∗ tree l pl ∗ tree r pr) ∗ R) :=
    ⟨_, ⟨h1, h2, d, rfl, hn, hr⟩, s⟩
  have M1 := models_mono (sep_assoc _ _ _) M
  refine ⟨hp, models_read M1, pl, pr, ?_, ?_, ?_⟩
  · have := models_mono (fun h x => sep_mono (fun h x => x) (sep_assoc _ _ _) h x) M1
    exact models_read (models_mono (focus2 _ _ _) this)
  · have := models_mono (fun h x => sep_mono (fun h x => x)
      (fun h x => sep_mono (fun h x => x) (sep_assoc _ _ _) h (sep_assoc _ _ _ h x)) h x) M1
    have := models_mono (focus2 _ _ _) this
    have := models_mono (fun h x => sep_mono (fun h x => x) (focus2 _ _ _) h x) this
    exact models_read (models_mono (focus2 _ _ _) this)
  · obtain ⟨g, gx, gs⟩ := M1
    obtain ⟨_, g2, d1, rfl, _, ⟨_, g4, d2, rfl, _, ⟨_, g6, d3, rfl, _, x⟩⟩⟩ :=
      sep_mono (fun h x => x) (fun h x => sep_mono (fun h x => x) (sep_assoc _ _ _) h
        (sep_assoc _ _ _ h x)) g gx
    -- frame out the three cells
    refine ⟨g6, x, fun a w e => gs a w ?_⟩
    have u : ∀ (h1 h2 : Heap) a w, Heap.Disj h1 h2 → h2 a = some w → Heap.union h1 h2 a = some w :=
      fun h1 h2 a w d e => by
        rcases d a with z | z
        · rw [Heap.union_none_left z]; exact e
        · simp_all
    exact u _ _ _ _ d1 (u _ _ _ _ d2 (u _ _ _ _ d3 e))

/-- `getLeft p`: `li 1; add; ld` (three instructions, one load). -/
def getLeft (p : Exp) : Sys Exp := do
  let o ← imm 1
  let q ← add p o
  load q

theorem getLeft_cost (p : Exp) : costOf (getLeft p) = mk 3 1 0 0 0 := by simp_cost

/-- **Child pointer load.** With `p` in register 0, `getLeft` puts the left
child pointer of the modelled node in register 18. -/
theorem getLeft_spec {l r : Tree} {v p : Nat} {R : Assn} (st : MSt) (hp : st.regs 0 = p)
    (m : Models st.mem (tree (.node l v r) p ∗ R)) :
    ∃ pl pr, (srun (gen (getLeft (arg 0))) st).regs 18 = pl ∧
      Models (srun (gen (getLeft (arg 0))) st).mem ((tree l pl ∗ tree r pr) ∗ R) := by
  obtain ⟨_, _, pl, pr, e1, _, M⟩ := tree_node_read m
  refine ⟨pl, pr, ?_, ?_⟩
  · have : gen (getLeft (arg 0)) =
      .seq (.seq (.basic (.li 16 1)) (.basic (.add 17 0 16))) (.basic (.ld 18 17)) := rfl
    simp [this, srun, execB, upd, hp, e1]
  · have : (srun (gen (getLeft (arg 0))) st).mem = st.mem := rfl
    rw [this]; exact M

/-- **In-place value update** keeps the tree shape. -/
theorem setVal_tree {mem} {l r : Tree} {v w p : Nat} {R : Assn}
    (m : Models mem (tree (.node l v r) p ∗ R)) :
    Models (upd mem p w) (tree (.node l w r) p ∗ R) := by
  obtain ⟨h, ⟨h1, h2, d, rfl, ⟨hp, pl, pr, hn⟩, hr⟩, s⟩ := m
  have M : Models mem ((p ↦ v) ∗ (((p + 1 ↦ pl) ∗ (p + 2 ↦ pr) ∗ tree l pl ∗ tree r pr) ∗ R)) :=
    models_mono (sep_assoc _ _ _) ⟨_, ⟨h1, h2, d, rfl, hn, hr⟩, s⟩
  obtain ⟨g, gx, gs⟩ := models_store (w := w) M
  obtain ⟨g', gx'⟩ : ∃ g', g' = g ∧ (((p ↦ w) ∗ (p + 1 ↦ pl) ∗ (p + 2 ↦ pr) ∗ tree l pl ∗ tree r pr) ∗ R) g :=
    ⟨g, rfl, sep_assoc' _ _ _ g gx⟩
  obtain ⟨k1, k2, dk, rfl, kn, kr⟩ := gx'.2
  exact ⟨_, ⟨k1, k2, dk, rfl, ⟨hp, pl, pr, kn⟩, kr⟩, gs⟩

end FormLang.Sys.Arena
