import FormLang.Stage2.TermCompactMove

/-!
# Forward every global and identify the moved graph

`relocate` uses the old pointer read from each not-yet-written word and the
forwarding link at that *old* address. Only after this loop is it safe to
reuse the link words for chaining. `Graph` below contains no claim about
`+3` and can therefore be transported across reindexing and a cold sweep.
-/
namespace FormLang.Stage2.TermCompact
open Isa TermMemo

variable {m z t u : Mem} {n g i j k : Nat}

def relocateOne (t : Mem) (heap j : Nat) : Option Mem :=
  let node := t (root j)
  let q := t (node+3)
  if q < 2600000 then none else
  if q ≥ heap then none else
  some (upd t (root j) q)

def relocate (t : Mem) (heap : Nat) : Nat → Option Mem
  | 0 => some (upd t 9902 (heap + 3600000))
  | j+1 => (relocate t heap j).bind fun u => relocateOne u heap j

private structure Relocating (m z t : Mem) (n g k : Nat) (u : Mem) : Prop where
  high : ∀ a, 2600000 ≤ a → u a = t a
  watermark : u 9902 = addr (rank z n) + 3600000
  pending : ∀ j, k ≤ j → j < g+g → u (root j) = m (root j)
  done : ∀ j, j < k → u (root j) = forward z (m (root j))

private theorem relocation (h : Input m n g) (a : Moving m z n t)
    (flags : ∀ i, i < n → (Flag z i ↔ Reach m g i)) (hk : k ≤ g+g) :
    ∃ u, relocate t (addr (rank z n)) k = some u ∧ Relocating m z t n g k u := by
  induction k with
  | zero =>
    refine ⟨_, rfl, ?_, ?_, ?_, fun _ hj => by omega⟩
    · intro i hi; rw [upd, ite_eq_right (by omega)]
    · simp [upd]
    · intro j _ hj
      have := root_range h.globals hj
      rw [upd, ite_eq_right (by omega), a.low _ (by omega)]
  | succ k ih =>
    obtain ⟨u, run, inv⟩ := ih (by omega)
    obtain ⟨i, hi, eq⟩ := h.roots k hk
    have fi := (flags i hi).mpr (.seed hk eq)
    have fwd : u (addr i+3) = addr (rank z i) :=
      (inv.high _ (by unfold addr; omega)).trans (a.sent i hi fi)
    have lo : 2600000 ≤ addr (rank z i) := by unfold addr; omega
    have lt := addr_lt.mpr (rank_lt fi hi)
    have r := root_range h.globals hk
    refine ⟨upd u (root k) (addr (rank z i)), ?_, ?_, ?_, ?_, ?_⟩
    · rw [relocate, run]
      change relocateOne u _ _ = _
      simp [relocateOne, inv.pending k (Nat.le_refl _) hk, eq, fwd,
        Nat.not_lt_of_ge lo, Nat.not_le_of_lt lt]
    · intro a hi; rw [upd, ite_eq_right (by omega), inv.high a hi]
    · rw [upd, ite_eq_right (by omega), inv.watermark]
    · intro j hj hg
      rw [upd, ite_eq_right (by unfold root; omega), inv.pending _ (by omega) hg]
    · intro j hj
      by_cases same : j = k
      · subst j; simp [upd, eq, forward_addr]
      · rw [upd, ite_eq_right (by unfold root; omega), inv.done _ (by omega)]

/-- All surviving observations after relocation. -/
structure Graph (m z : Mem) (n g : Nat) (u : Mem) : Prop where
  flags : ∀ i, i < n → (Flag z i ↔ Reach m g i)
  rows : ∀ i, Reach m g i → row u (rank z i) = translate z (row m i)
  roots : ∀ j, j < g+g → u (root j) = forward z (m (root j))
  watermark : u 9902 = addr (rank z n) + 3600000

/-- The guarded compactor through the end of `relocate`, deliberately
returning the actual output heap pointer as well as the physical memory. -/
def compact (m : Mem) (n g : Nat) : Option (Mem × Nat) := do
  let (t,heap) ← move (mark m n g) n
  let u ← relocate t heap (g+g)
  return (u,heap)

theorem compact_spec (h : Input m n g) :
    let z := mark m n g
    ∃ u, compact m n g = some (u, addr (rank z n)) ∧ Graph m z n g u := by
  obtain ⟨t, moved, a⟩ := move_spec h (Nat.le_refl _)
  have flags := (mark_spec h).2
  obtain ⟨u, done, b⟩ := relocation h a flags (Nat.le_refl _)
  refine ⟨u, by simp [compact, moved, done], flags, ?_, b.done, b.watermark⟩
  intro i fi
  have preserved (d) : row u d = row t d := by
    ext <;> apply b.high <;> unfold addr <;> omega
  rw [preserved]
  exact a.copied i (fi.lt h) ((flags i (fi.lt h)).mpr fi)

theorem Graph.live (d : Graph m z n g u) (h : Input m n g) (r : Reach m g i) : Flag z i :=
  (d.flags i (r.lt h)).mpr r

theorem Graph.below (d : Graph m z n g u) (h : Input m n g) (r : Reach m g i) :
    rank z i < rank z n := rank_lt (d.live h r) (r.lt h)

/-- The least moved graph, in *both* directions. No abstract replacement
heap is postulated, and no dead or uninitialized row enters the new heap. -/
theorem Graph.moved_iff (d : Graph m z n g u) (h : Input m n g) (j : Nat) (w : Data) :
    (j < rank z n ∧ row u j = w) ↔
      ∃ i, Reach m g i ∧ rank z i = j ∧ translate z (row m i) = w := by
  constructor
  · rintro ⟨hj, rfl⟩
    obtain ⟨i, hi, f, rfl⟩ := rank_onto hj
    have r := (d.flags i hi).mp f
    exact ⟨i, r, rfl, (d.rows i r).symm⟩
  · rintro ⟨i, r, rfl, rfl⟩
    exact ⟨d.below h r, d.rows i r⟩

theorem Graph.global (d : Graph m z n g u) (hj : j < g+g) (e : m (root j) = addr i) :
    u (root j) = addr (rank z i) := by rw [d.roots _ hj, e, forward_addr]

/-- Repeated and shared global pointers are allowed. Equality is preserved
and reflected, including between the type and term fields. -/
theorem Graph.pointers (d : Graph m z n g u) (h : Input m n g) (hi : i < g+g) (hj : j < g+g) :
    u (root i) = u (root j) ↔ m (root i) = m (root j) := by
  obtain ⟨a, _, ea⟩ := h.roots i hi
  obtain ⟨b, _, eb⟩ := h.roots j hj
  rw [d.global hi ea, d.global hj eb, ea, eb, addr_inj, addr_inj,
    rank_inj (d.live h (.seed hi ea)) (d.live h (.seed hj eb))]

theorem Graph.pair (d : Graph m z n g u) (r : Reach m g i) (big : 2 ≤ (row m i).tag)
    (ea : (row m i).a = addr j) (eb : (row m i).b = addr k) :
    row u (rank z i) = {(row m i) with a := addr (rank z j), b := addr (rank z k)} := by
  rw [d.rows _ r, translate, ite_eq_right (Nat.not_lt_of_ge big), ea, eb, forward_addr, forward_addr]

theorem Graph.free (d : Graph m z n g u) (r : Reach m g i) :
    (row u (rank z i)).free = (row m i).free := by rw [d.rows _ r, translate_free]

/-- The output is itself suitable for the next collection. -/
theorem Graph.input (d : Graph m z n g u) (h : Input m n g) : Input u (rank z n) g := by
  refine ⟨Nat.le_trans (rank_bound _ _) h.cap, h.nonempty, h.globals, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨i, _, e⟩ := h.roots j hj
    exact ⟨rank z i, d.below h (.seed hj e), d.global hj e⟩
  · intro j hj
    obtain ⟨i, hi, f, rfl⟩ := rank_onto hj
    rw [d.rows i ((d.flags i hi).mp f), translate]
    split <;> exact h.tags i hi
  · intro j hj big
    obtain ⟨i, hi, f, rfl⟩ := rank_onto hj
    have r := (d.flags i hi).mp f
    have ge : 2 ≤ (row m i).tag := by
      rw [d.rows _ r, translate] at big; split at big <;> exact big
    obtain ⟨a, b, ha, hb, ea, eb⟩ := h.older i hi ge
    have fa := d.live h (Reach.child r ⟨ge, .inl ea⟩)
    have fb := d.live h (Reach.child r ⟨ge, .inr eb⟩)
    rw [d.pair r ge ea eb]
    exact ⟨rank z a, rank z b, rank_lt fa ha, rank_lt fb hb, rfl, rfl⟩

/-- Any constructor algebra or fold over the represented DAG. Atom fields
are scalar, so field `b` is copied but never followed. -/
inductive Eval {α : Type} (atom : Nat → Nat → α) (pair : Nat → α → α → α)
    (m : Mem) : Nat → α → Prop where
  | atomAt {i : Nat} : (row m i).tag < 2 → Eval atom pair m i (atom (row m i).tag (row m i).a)
  | pairAt {i a b : Nat} {x y : α} : 2 ≤ (row m i).tag →
      (row m i).a = addr a → (row m i).b = addr b → a < i → b < i →
      Eval atom pair m a x → Eval atom pair m b y → Eval atom pair m i (pair (row m i).tag x y)

theorem Graph.eval {α : Type} {atom : Nat → Nat → α} {pair : Nat → α → α → α} {x : α}
    (d : Graph m z n g u) (h : Input m n g) (e : Eval atom pair m i x) (r : Reach m g i) :
    Eval atom pair u (rank z i) x := by
  induction e with
  | @atomAt i small =>
    have eq : row u (rank z i) = row m i := by rw [d.rows _ r, translate, ite_eq_left small]
    rw [← eq]
    exact .atomAt (by rw [eq]; exact small)
  | @pairAt i a b x y big ea eb ha hb _ _ ila ilb =>
    have ra := Reach.child r ⟨big, .inl ea⟩
    have rb := Reach.child r ⟨big, .inr eb⟩
    have eq := d.pair r big ea eb
    have tag : (row u (rank z i)).tag = (row m i).tag := by rw [eq]
    rw [← tag]
    exact .pairAt (by rw [tag]; exact big) (congrArg Data.a eq) (congrArg Data.b eq)
      (rank_lt (d.live h ra) ha) (rank_lt (d.live h rb) hb) (ila ra) (ilb rb)

/-- Read the global from *new memory* and recover the same interpretation. -/
theorem Graph.root_eval {α : Type} {atom : Nat → Nat → α} {pair : Nat → α → α → α} {x : α}
    (d : Graph m z n g u) (h : Input m n g) (hj : j < g+g) (e : m (root j) = addr i)
    (old : Eval atom pair m i x) :
    ∃ p, p < rank z n ∧ u (root j) = addr p ∧ Eval atom pair u p x :=
  ⟨_, d.below h (.seed hj e), d.global hj e, d.eval h old (.seed hj e)⟩

end FormLang.Stage2.TermCompact
