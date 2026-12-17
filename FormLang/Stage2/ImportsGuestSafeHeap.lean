import FormLang.Stage2.ImportsGuestSafetyRules

/-!
# Physical resource invariant for the resolver

A ticket charges an unvisited node's source length to the byte counter
checked by `span`. It is consumed at `visit`, not at `done`. No correctness
of the dictionary, resolution order, requested names or line parser is
needed. Both snapshot layouts are disjoint from the two output arenas.
-/
namespace FormLang.Stage2.ImportsGuest.Safety

abbrev Ram := Nat → Nat
abbrev Tickets := List (Nat × Nat)

def weight (xs : Tickets) := (xs.map Prod.snd).sum

def InputCell (i : Nat) := 524288 ≤ i ∧ i < 917504 ∨ 2700000 ≤ i ∧ i < 4797152

def Reads (m n : Ram) := ∀ i, InputCell i → n i = m i

structure Text (m : Ram) (p e lim : Nat) : Prop where
  range : (524288 ≤ p ∧ e < 917504) ∨ (2700000 ≤ p ∧ e < 4797152)
  bound : e < lim
  le : p ≤ e
  zero : m e = 0
  live : ∀ i, p ≤ i → i < e → m i ≠ 0

/-- Only addresses behind the allocation cursor can be nodes. -/
def Node (h a : Nat) := 4800000 ≤ a ∧ a + 5 ≤ h ∧ a % 5 = 0

def Link (h i : Nat) :=
  i = 5000 ∨ 4800000 ≤ i ∧ i < h ∧ (i % 5 = 1 ∨ i % 5 = 2)

/-- While indexing, *all* sources have tickets. During DFS an entry
marked visiting or complete can no longer be used to enter `visit`. -/
structure Heap (indexing : Bool) (lim h : Nat) (m : Ram) (xs : Tickets) : Prop where
  floor : 4800000 ≤ h
  stride : h % 5 = 0
  links : ∀ i, Link h i → m i = 0 ∨ i < m i ∧ Node h (m i)
  sources : ∀ a, Node h a → (indexing = true ∨ m (a+4) ≠ 1 ∧ m (a+4) ≠ 2) →
    m (a+3) ≠ 0 → ∃ e, Text m (m (a+3)) e lim ∧ (a,e - m (a+3)) ∈ xs

variable {m n : Ram} {p q e lim h k a i : Nat} {xs ys : Tickets} {b : Bool}

theorem Text.cell (t : Text m p e lim) (lo : p ≤ i) (hi : i ≤ e) : InputCell i := by
  have := t.range; unfold InputCell; omega

theorem Text.suffix (t : Text m p e lim) (lo : p ≤ q) (hi : q ≤ e) : Text m q e lim :=
  ⟨by have := t.range; omega, t.bound, hi, t.zero, fun i l => t.live i (Nat.le_trans lo l)⟩

theorem Text.frame (t : Text m p e lim) (same : Reads m n) : Text n p e lim := by
  refine ⟨t.range,t.bound,t.le,(same e (t.cell t.le (Nat.le_refl _))).trans t.zero,?_⟩
  intro i lo hi
  rw [same _ (t.cell lo (Nat.le_of_lt hi))]; exact t.live _ lo hi

theorem Node.grow (node : Node h a) (le : h ≤ k) : Node k a :=
  ⟨node.1,Nat.le_trans node.2.1 le,node.2.2⟩

theorem Link.lt (link : Link h i) (floor : 4800000 ≤ h) : i < h := by
  unfold Link at link; omega

theorem Heap.empty (zero : m 5000 = 0) : Heap true lim 4800000 m [] := by
  refine ⟨Nat.le_refl _,by decide,?_,?_⟩
  · rintro j (rfl | bad)
    · exact .inl zero
    · omega
  · intro j hj; unfold Node at hj; omega

theorem Heap.frame (db : Heap b lim h m xs) (same : ∀ j, j = 5000 ∨ 4800000 ≤ j → n j = m j)
    (read : Reads m n) : Heap b lim h n xs := by
  refine ⟨db.floor,db.stride,?_,?_⟩
  · intro j hj
    rw [same _ (hj.imp_right And.left)]; exact db.links _ hj
  · intro j hj
    have := hj.1
    rw [same (j+4) (.inr (by omega)),same (j+3) (.inr (by omega))]
    intro fresh nz
    obtain ⟨endp,t,mem⟩ := db.sources j hj fresh nz
    exact ⟨_,t.frame read,mem⟩

/-- Record precisely the source just scanned. The cursor and delimiter
are validated before any subsequent use of the source field. -/
theorem Heap.bind (db : Heap true lim h m xs) (node : Node h a) (text : Text m p e lim) :
    Heap true lim h (Isa.upd m (a+3) p) ((a,e-p) :: xs) := by
  have read : Reads m (Isa.upd m (a+3) p) := by
    intro j hj; unfold InputCell at hj; have := node.1
    exact ite_eq_right (show j ≠ a+3 by omega)
  refine ⟨db.floor,db.stride,?_,?_⟩
  · intro j hj
    have ne : j ≠ a+3 := by unfold Node at node; unfold Link at hj; omega
    rw [show Isa.upd m (a+3) p j = m j from ite_eq_right ne]
    exact db.links j hj
  · intro j hj _
    by_cases eq : j = a
    · subst j
      rw [show Isa.upd m (a+3) p (a+3) = p from ite_eq_left rfl]
      exact fun _ => ⟨_,text.frame read,.head _⟩
    rw [show Isa.upd m (a+3) p (j+3) = m (j+3) from ite_eq_right (by omega)]
    intro nz
    obtain ⟨endp,t,mem⟩ := db.sources j hj (.inl rfl) nz
    exact ⟨_,t.frame read,.tail _ mem⟩

/-- Marking disables this node but changes neither links nor other nodes.
At `visit` the ticket is withdrawn. At `missing` and `done` the same
argument applies without a withdrawal. -/
theorem Heap.mark (db : Heap b lim h m xs) (node : Node h a) (tag : k = 1 ∨ k = 2)
    (retain : ∀ j l, j ≠ a → (j,l) ∈ xs → (j,l) ∈ ys) :
    Heap false lim h (Isa.upd m (a+4) k) ys := by
  have read : Reads m (Isa.upd m (a+4) k) := by
    intro j hj; unfold InputCell at hj; have := node.1
    exact ite_eq_right (show j ≠ a+4 by omega)
  refine ⟨db.floor,db.stride,?_,?_⟩
  · intro j hj
    have ne : j ≠ a+4 := by unfold Node at node; unfold Link at hj; omega
    rw [show Isa.upd m (a+4) k j = m j from ite_eq_right ne]
    exact db.links j hj
  · intro j hj fresh
    have diff : j ≠ a := by
      rintro rfl
      rw [show Isa.upd m (j+4) k (j+4) = k from ite_eq_left rfl] at fresh
      exact tag.elim (fresh.resolve_left (by decide)).1 (fresh.resolve_left (by decide)).2
    have ne : j+3 ≠ a+4 := by unfold Node at node hj; omega
    rw [show Isa.upd m (a+4) k (j+4) = m (j+4) from ite_eq_right (by omega)] at fresh
    rw [show Isa.upd m (a+4) k (j+3) = m (j+3) from ite_eq_right ne]
    intro nz
    obtain ⟨endp,t,mem⟩ := db.sources j hj (.inr (fresh.resolve_left (by decide))) nz
    exact ⟨_,t.frame read,retain j _ diff mem⟩

theorem Heap.spend (db : Heap b lim h m xs) (node : Node h a)
    (fresh : b = true ∨ m (a+4) ≠ 1 ∧ m (a+4) ≠ 2) (nz : m (a+3) ≠ 0) :
    ∃ ys e, Text m (m (a+3)) e lim ∧ weight xs = weight ys + (e - m (a+3)) ∧
      Heap false lim h (Isa.upd m (a+4) 1) ys := by
  obtain ⟨endp,t,mem⟩ := db.sources a node fresh nz
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
  refine ⟨l ++ r,endp,t,?_,db.mark node (.inl rfl) ?_⟩
  · simp only [weight,List.map_append,List.map_cons,List.sum_append,List.sum_cons]; omega
  · intro j u diff present
    simpa [diff] using present

end FormLang.Stage2.ImportsGuest.Safety
