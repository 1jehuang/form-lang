import FormLang.Stage2.TermMemoInvariant

/-!
# `term.form` collection: unmark, seed both globals, trace in reverse

Slot numbers are only loop counters. All reads and writes below use actual
word addresses, including pointer loads through the two child fields. The
initial `+3` links need not be marks or even valid addresses. The reverse
scan proves *exact* reachability, not just inclusion of the roots.
-/
namespace FormLang.Stage2.TermCompact
open Isa TermMemo

def root (j : Nat) := 10000+j
def link (i : Nat) := addr i + 3

theorem addr_inj {i j} : addr i = addr j ↔ i = j := by unfold addr; omega

theorem addr_lt {i j} : addr i < addr j ↔ i < j := by unfold addr; omega

theorem link_inj {i j} : link i = link j ↔ i = j := by unfold link addr; omega

theorem root_range {j g} (cap : g ≤ 16384) (h : j < g+g) :
    10000 ≤ root j ∧ root j < 42768 := by unfold root; omega

/-- Entire immutable payload, including the cached maximum free index. -/
@[ext] structure Data where
  tag : Nat
  a : Nat
  b : Nat
  free : Nat

def row (m : Mem) (i : Nat) : Data :=
  ⟨m (addr i), m (addr i+1), m (addr i+2), m (addr i+5)⟩

def Edge (m : Mem) (p i : Nat) :=
  2 ≤ (row m p).tag ∧ ((row m p).a = addr i ∨ (row m p).b = addr i)

/-- Conditions on a collection boundary. No assumption on the previous
contents of scratch, the links or the bucket heads. Only globals are roots. -/
structure Input (m : Mem) (n g : Nat) : Prop where
  cap : n ≤ capacity
  nonempty : 0 < g
  globals : g ≤ 16384
  roots : ∀ j, j < g+g → ∃ i, i < n ∧ m (root j) = addr i
  tags : ∀ i, i < n → (row m i).tag ≤ 4
  older : ∀ p, p < n → 2 ≤ (row m p).tag →
    ∃ a b, a < p ∧ b < p ∧ (row m p).a = addr a ∧ (row m p).b = addr b

variable {m t u : Mem} {n g i j p k : Nat}

theorem Input.pos (h : Input m n g) : 0 < n := by
  obtain ⟨_, h, _⟩ := h.roots 0 (by have := h.nonempty; omega)
  omega

theorem Input.edge_lt (h : Input m n g) (hp : p < n) (e : Edge m p i) : i < p := by
  obtain ⟨a,b,ha,hb,eq1,eq2⟩ := h.older p hp e.1
  rcases e.2 with f|f
  · rw [eq1, addr_inj] at f; exact f ▸ ha
  · rw [eq2, addr_inj] at f; exact f ▸ hb

inductive Reach (m : Mem) (g : Nat) : Nat → Prop where
  | seed {j i : Nat} : j < g+g → m (root j) = addr i → Reach m g i
  | child {p i : Nat} : Reach m g p → Edge m p i → Reach m g i

theorem Reach.lt (h : Input m n g) (r : Reach m g i) : i < n := by
  induction r with
  | seed hj eq =>
    obtain ⟨i,hi,ei⟩ := h.roots _ hj
    rw [ei, addr_inj] at eq; exact eq ▸ hi
  | child _ e ih => exact Nat.lt_trans (h.edge_lt ih e) ih

/-- The start, end and stride of all four heap scans and both root scans. -/
theorem cursors (i j n g : Nat) :
    addr 0 = 2600000 ∧ addr (i+1) = addr i + 6 ∧ addr (i+1) - 6 = addr i ∧
    (addr i < addr n ↔ i < n) ∧ (addr i > 2600000 ↔ 0 < i) ∧
    root 0 = 10000 ∧ root (j+1) = root j + 1 ∧ (root j < 10000+g+g ↔ j < g+g) := by
  unfold addr root; omega

def unmark (m : Mem) : Nat → Mem
  | 0 => m
  | i+1 => upd (unmark m i) (link i) 0

def seed (m : Mem) : Nat → Mem
  | 0 => m
  | j+1 =>
    let t := seed m j
    let node := t (root j)
    upd t (node+3) 1

def visit (t : Mem) (p : Nat) : Mem :=
  if t (link p) = 0 then t else
  if t (addr p) < 2 then t else
  let a := t (addr p+1)
  let b := t (addr p+2)
  upd (upd t (a+3) 1) (b+3) 1

def trace : Nat → Mem → Mem
  | 0, t => t
  | p+1, t => trace p (visit t p)

def mark (m : Mem) (n g : Nat) := trace n (seed (unmark m n) (g+g))

def Flag (t : Mem) (i : Nat) := t (link i) ≠ 0

/-- No write anywhere outside the old link words. -/
def Links (n : Nat) (m t : Mem) := ∀ a, (∀ i, i < n → a ≠ link i) → t a = m a

theorem Links.refl (n m) : Links n m m := fun _ _ => rfl

theorem Links.write (h : Links n m t) (hi : i < n) (v) : Links n m (upd t (link i) v) := by
  intro a outside
  rw [upd, ite_eq_right (outside i hi), h a outside]

theorem Links.low (h : Links n m t) {a} (lo : a < 2600000) : t a = m a := by
  apply h
  intro i _; unfold link addr; omega

theorem Links.row (h : Links n m t) (p : Nat) : row t p = row m p := by
  ext <;> apply h <;> intro i _ <;> unfold link addr <;> omega

theorem unmark_spec (m : Mem) (n : Nat) :
    Links n m (unmark m n) ∧ ∀ i, i < n → ¬ Flag (unmark m n) i := by
  induction n with
  | zero => exact ⟨.refl _ _, fun i hi => by omega⟩
  | succ n ih =>
    rw [unmark]
    refine ⟨?_, ?_⟩
    · apply Links.write (i := n) _ (by omega)
      exact fun a away => ih.1 a fun j hj => away j (by omega)
    · intro i hi
      by_cases eq : i = n
      · simp [Flag, upd, eq]
      · have := ih.2 i (by omega)
        simpa [Flag, upd, link_inj, eq] using this

/-- Exact effect of seeding the first `j` words of the global term/type
pairs, even with repeated roots and nonzero garbage in all old links. -/
theorem seed_spec (h : Input m n g) (hj : j ≤ g+g) :
    let t := seed (unmark m n) j
    Links n m t ∧ ∀ i, i < n → (Flag t i ↔ ∃ d, d < j ∧ m (root d) = addr i) := by
  induction j with
  | zero =>
    obtain ⟨l, f⟩ := unmark_spec m n
    exact ⟨l, fun i hi => by simp [seed, f _ hi]⟩
  | succ j ih =>
    obtain ⟨l, f⟩ := ih (by omega)
    obtain ⟨p, hp, eq⟩ := h.roots j hj
    have read := l.low (a := root j) (by have := root_range h.globals hj; omega)
    rw [seed]
    dsimp only
    rw [read, eq]
    refine ⟨l.write hp 1, ?_⟩
    intro i hi
    by_cases same : i = p
    · subst i
      exact iff_of_true (by simp [Flag, upd, link]) ⟨j, by omega, eq⟩
    · have diff : link i ≠ addr p + 3 := mt link_inj.mp same
      have keep : Flag (upd (seed (unmark m n) j) (addr p+3) 1) i ↔
          Flag (seed (unmark m n) j) i := by simp [Flag, upd, diff]
      rw [keep, f i hi]
      constructor
      · rintro ⟨d, hd, ed⟩; exact ⟨d, by omega, ed⟩
      · rintro ⟨d, hd, ed⟩
        by_cases e : d = j
        · subst d; rw [eq, addr_inj] at ed; exact False.elim (same ed.symm)
        · exact ⟨d, by omega, ed⟩

/-- The actual two ordered writes are exactly one graph step. -/
theorem visit_spec (h : Input m n g) (l : Links n m t) (hp : p < n) :
    Links n m (visit t p) ∧ ∀ i, Flag (visit t p) i ↔ Flag t i ∨ Flag t p ∧ Edge m p i := by
  have roweq := l.row p
  simp only [visit, show t (addr p) = (row m p).tag from congrArg Data.tag roweq,
    show t (addr p+1) = (row m p).a from congrArg Data.a roweq,
    show t (addr p+2) = (row m p).b from congrArg Data.b roweq]
  by_cases dead : t (link p) = 0
  · simp [dead, l, Flag]
  by_cases leaf : (row m p).tag < 2
  · simp [dead, leaf, l, Flag, Edge, Nat.not_le_of_lt leaf]
  have big := Nat.le_of_not_lt leaf
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.older p hp big
  simp only [ite_eq_right dead, ite_eq_right leaf, ea, eb]
  refine ⟨(l.write (Nat.lt_trans ha hp) 1).write (Nat.lt_trans hb hp) 1, ?_⟩
  intro i
  unfold link at dead
  simp only [Flag, upd, link, Nat.add_right_cancel_iff, Edge, ea, eb, big]
  grind

private structure Frontier (m : Mem) (n g k : Nat) (t : Mem) : Prop where
  frame : Links n m t
  sound : ∀ i, i < n → Flag t i → Reach m g i
  roots : ∀ j i, j < g+g → m (root j) = addr i → Flag t i
  closed : ∀ p i, k ≤ p → p < n → Flag t p → Edge m p i → Flag t i

private theorem Frontier.down (h : Input m n g) (hp : p < n) (f : Frontier m n g (p+1) t) :
    Frontier m n g p (visit t p) := by
  obtain ⟨l, visit⟩ := visit_spec h f.frame hp
  refine ⟨l, ?_, ?_, ?_⟩
  · intro i hi marked
    rcases (visit i).mp marked with old|⟨flag, edge⟩
    · exact f.sound i hi old
    · exact .child (f.sound p hp flag) edge
  · intro j i hj eq; exact (visit i).mpr (.inl (f.roots j i hj eq))
  · intro q i lo hi flag edge
    have prev : Flag t q := by
      rcases (visit q).mp flag with old|⟨_, e⟩
      · exact old
      · have := h.edge_lt hp e; omega
    apply (visit i).mpr
    by_cases eq : q = p
    · subst q; exact .inr ⟨prev, edge⟩
    · exact .inl (f.closed q i (by omega) hi prev edge)

private theorem Frontier.run (h : Input m n g) (hk : k ≤ n) (f : Frontier m n g k t) :
    Frontier m n g 0 (trace k t) := by
  induction k generalizing t with
  | zero => exact f
  | succ k ih => exact ih (by omega) (f.down h hk)

theorem mark_spec (h : Input m n g) :
    Links n m (mark m n g) ∧ ∀ i, i < n → (Flag (mark m n g) i ↔ Reach m g i) := by
  obtain ⟨l, flags⟩ := seed_spec h (Nat.le_refl (g+g))
  have init : Frontier m n g n (seed (unmark m n) (g+g)) := by
    refine ⟨l, ?_, ?_, fun _ _ lo hi => by omega⟩
    · intro i hi f
      obtain ⟨_, hj, eq⟩ := (flags i hi).mp f
      exact .seed hj eq
    · intro j i hj eq
      exact (flags i (Reach.lt h (.seed hj eq))).mpr ⟨j, hj, eq⟩
  have f := init.run h (Nat.le_refl _)
  refine ⟨f.frame, fun i hi => ⟨f.sound i hi, ?_⟩⟩
  intro r
  clear hi
  induction r with
  | seed hj eq => exact f.roots _ _ hj eq
  | child rp edge ih => exact f.closed _ _ (Nat.zero_le _) (rp.lt h) ih edge

end FormLang.Stage2.TermCompact
