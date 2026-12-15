import FormLang.Stage2.TermCompactRoots

/-!
# Rebuild `op = 9` hash chains after relocating roots

For each bucket the new head is the newest row in that bucket, with a link
to the preceding such row or zero. Each variable cache cell is initialized
on its own turn. No pre-zeroed banks or valid leftover chains are assumed.
-/
namespace FormLang.Stage2.TermCompact
open Isa TermMemo

variable {m t : Mem} {n g i j p k a : Nat}

/-- `bucket` through `lookup` on the reindex path. The larger child is
chosen by the same comparison, even for an alias. -/
def bucket (x : Data) :=
  if x.tag = 0 then 9900 + x.tag else
  if x.tag = 1 then 9900 + x.tag else
  let p := if x.a ≥ x.b then x.a else x.b
  if p ≥ 2750000 then p + 4 else p + 14010000 + x.tag

/-- Words made available when child `i` is visited. -/
def Heads (i p : Nat) := p = addr i+4 ∨
  i < 25000 ∧ addr i+14010000+2 ≤ p ∧ p ≤ addr i+14010000+4

def Bank (k p : Nat) := p = 9900 ∨ p = 9901 ∨ ∃ i, i < k ∧ Heads i p

theorem Bank.mono (b : Bank k p) (le : k ≤ n) : Bank n p := by
  rcases b with h|h|⟨i,hi,f⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, Nat.lt_of_lt_of_le hi le, f⟩)

theorem Bank.next (k p) : Bank (k+1) p ↔ Bank k p ∨ Heads k p := by
  constructor
  · rintro (h|h|⟨i,hi,f⟩)
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · by_cases same : i = k
      · subst i; exact .inr f
      · exact .inl (.inr (.inr ⟨i, by omega, f⟩))
  · rintro (h|h)
    · exact h.mono (by omega)
    · exact .inr (.inr ⟨k, by omega, h⟩)

theorem Bank.bounds (b : Bank k p) (cap : k ≤ capacity) :
    (p = 9900 ∨ p = 9901 ∨ 2600000 ≤ p) ∧ p < 16777216 := by
  unfold capacity at cap
  rcases b with h|h|⟨i,hi,f⟩
  · omega
  · omega
  · unfold Heads addr at f; omega

theorem Bank.fresh (b : Bank k p) (cap : k < capacity) : ¬ Heads k p := by
  unfold capacity at cap
  rcases b with h|h|⟨i,hi,f⟩
  · unfold Heads addr; omega
  · unfold Heads addr; omega
  · unfold Heads addr at *; omega

/-- No bucket can be a link or immutable field of a supported row. -/
theorem Bank.separate (b : Bank k p) (hi : i < capacity) {d} (hd : d ≤ 3 ∨ d = 5) :
    p ≠ addr i + d := by
  unfold capacity at hi
  rcases b with h|h|⟨j,hj,f⟩
  · unfold addr; omega
  · unfold addr; omega
  · unfold Heads addr at *; omega

theorem Input.bank (h : Input m n g) (hi : i < n) : Bank i (bucket (row m i)) := by
  have bound := h.tags i hi
  unfold bucket
  split
  · rename_i eq; exact .inl (by omega)
  split
  · rename_i eq; exact .inr (.inl (by omega))
  have big : 2 ≤ (row m i).tag := by omega
  obtain ⟨a,b,ha,hb,ea,eb⟩ := h.older i hi big
  have child (j) (lt : j < i) : Bank i
      (if addr j ≥ 2750000 then addr j + 4 else addr j + 14010000 + (row m i).tag) := by
    refine .inr (.inr ⟨j, lt, ?_⟩)
    unfold Heads addr; split <;> omega
  dsimp only
  rw [ea, eb]
  split <;> first | exact child _ ha | exact child _ hb

/-- `link_node` with the actual sequence of stores, including the old
head read and clearing three tag-specific heads only below the split. -/
def install (t : Mem) (i p slots : Nat) : Mem × Nat :=
  let node := addr i
  let t := upd t (node+3) (t p)
  let t := upd t (node+4) 0
  let t := upd t p node
  if node ≥ 2750000 then (t, slots) else
  let t := upd t (75000+slots) 0
  let q := node+14010000
  let t := upd t (q+2) 0
  let t := upd t (q+3) 0
  (upd t (q+4) 0, slots+1)

def reindex (m : Mem) : Nat → Mem × Nat
  | 0 => (upd (upd m 9900 0) 9901 0, 0)
  | i+1 =>
    let (t,slots) := reindex m i
    install t i (bucket (row t i)) slots

/-- Newest matching index among the first `k`, in old-to-new scan order. -/
def newest (m : Mem) (p : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => if p = bucket (row m i) then addr i else newest m p i

theorem newest_outside (h : Input m n g) (le : k ≤ n) (outside : ¬Bank k p) :
    newest m p k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have no : ¬Bank k p := fun b => outside (b.mono (by omega))
    have ne : p ≠ bucket (row m k) := by
      intro e; subst p; exact no (h.bank le)
    rw [newest, ite_eq_right ne, ih (by omega) no]

/-- Readback as a predecessor or a genuine end-of-chain, not merely a
pointer lying inside the arena. -/
theorem newest_spec (m p k) :
    (newest m p k = 0 ∧ ∀ i, i < k → p ≠ bucket (row m i)) ∨
    ∃ i, i < k ∧ newest m p k = addr i ∧ p = bucket (row m i) ∧
      ∀ j, i < j → j < k → p ≠ bucket (row m j) := by
  induction k with
  | zero => exact .inl ⟨rfl, fun _ h => by omega⟩
  | succ k ih =>
    rw [newest]; split
    · rename_i eq
      exact .inr ⟨k, by omega, rfl, eq, fun _ gt lt => by omega⟩
    · rename_i ne
      rcases ih with ⟨z, out⟩|⟨i,hi,e,key,last⟩
      · refine .inl ⟨z, fun j hj => ?_⟩
        by_cases same : j = k
        · subst j; exact ne
        · exact out j (by omega)
      · refine .inr ⟨i, by omega, e, key, fun j gt lt => ?_⟩
        by_cases same : j = k
        · subst j; exact ne
        · exact last j gt (by omega)

private theorem install_slots (t i p) :
    (install t i p (min i 25000)).2 = min (i+1) 25000 := by
  unfold install addr; dsimp only; split <;> simp only <;> omega

/-- A word not in any of this turn's five write classes is unchanged. -/
private theorem install_frame (t : Mem) (np : a ≠ p) (nl : a ≠ link i)
    (nh : ¬Heads i a) (nv : i < 25000 → a ≠ 75000+i) :
    (install t i p (min i 25000)).1 a = t a := by
  unfold Heads addr at nh
  unfold link addr at nl
  unfold install addr; dsimp only
  split
  · simp only [upd]; grind
  · rw [Nat.min_eq_left (by omega)]
    simp only [upd]; grind

private theorem install_at (t : Mem) (b : Bank i p) (cap : i < capacity) :
    (install t i p (min i 25000)).1 p = addr i := by
  have fresh := b.fresh cap
  have := b.bounds (Nat.le_of_lt cap)
  unfold Heads addr at fresh
  unfold install addr; dsimp only
  split
  · simp [upd]
  · rw [Nat.min_eq_left (by omega)]; simp only [upd]; grind

private theorem install_link (t : Mem) (b : Bank i p) (cap : i < capacity) :
    (install t i p (min i 25000)).1 (link i) = t p := by
  have ne := b.separate cap (show 3 ≤ 3 ∨ 3 = 5 by decide)
  unfold addr at ne
  unfold install link addr; dsimp only
  split
  · simp only [upd]; grind
  · rw [Nat.min_eq_left (by omega)]; simp only [upd]; grind

private theorem install_zero (t : Mem) (b : Bank i p) (cap : i < capacity)
    (write : Heads i a ∨ i < 25000 ∧ a = 75000+i) :
    (install t i p (min i 25000)).1 a = 0 := by
  have fresh := b.fresh cap
  have := b.bounds (Nat.le_of_lt cap)
  unfold Heads addr at write fresh
  unfold install addr; dsimp only
  split
  · simp only [upd]; grind
  · rw [Nat.min_eq_left (by omega)]
    have hit : a = 2600000+6*i+4 ∨ a = 75000+i ∨ a = 2600000+6*i+14010000+2 ∨
        a = 2600000+6*i+14010000+3 ∨ a = 2600000+6*i+14010000+4 := by omega
    simp only [upd]; grind

/-- Concrete hash table readback, plus the fields needed across a sweep. -/
structure Indexed (m : Mem) (n k : Nat) (t : Mem) : Prop where
  data : ∀ i, i < n → row t i = row m i
  low : ∀ a, 9902 ≤ a → a < 42768 → t a = m a
  heads : ∀ p, Bank k p → t p = newest m p k
  links : ∀ i, i < k → t (link i) = newest m (bucket (row m i)) i
  vars : ∀ i, i < k → i < 25000 → t (75000+i) = 0

private theorem Indexed.init (m n) : Indexed m n 0 (reindex m 0).1 := by
  refine ⟨?_, ?_, ?_, fun _ hi => by omega, fun _ hi => by omega⟩
  · intro i _; ext <;> simp only [reindex, row, addr, upd] <;> grind
  · intro a lo hi; simp only [reindex, upd]; grind
  · rintro p (rfl|rfl|⟨_,hi,_⟩)
    · rfl
    · rfl
    · omega

private theorem Indexed.step (h : Input m n g) (hi : i < n) (a : Indexed m n i t) :
    Indexed m n (i+1) (install t i (bucket (row t i)) (min i 25000)).1 := by
  rw [a.data i hi]
  have cap := Nat.lt_of_lt_of_le hi h.cap
  have b := h.bank hi
  have bounds := b.bounds (Nat.le_of_lt cap)
  have frame (q) (np : q ≠ bucket (row m i)) (nl : q ≠ link i)
      (nh : ¬Heads i q) (nv : i < 25000 → q ≠ 75000+i) := install_frame t np nl nh nv
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    have jc := Nat.lt_of_lt_of_le hj h.cap
    have word (d) (hd : d ≤ 2 ∨ d = 5) :
        (install t i (bucket (row m i)) (min i 25000)).1 (addr j+d) = t (addr j+d) := by
      apply frame _ (Ne.symm (b.separate jc (by omega)))
      · unfold link addr; omega
      · exact fun f => (Bank.separate ((Bank.next i _).mpr (.inr f)) jc (by omega)) rfl
      · unfold addr; omega
    rw [← a.data j hj]
    exact Data.ext (word 0 (by decide)) (word 1 (by decide)) (word 2 (by decide)) (word 5 (by decide))
  · intro q lo up
    rw [frame _ (by omega) (by unfold link addr; omega) (by unfold Heads addr; omega) (by omega)]
    exact a.low q lo up
  · intro p bank
    rw [newest]
    split
    · subst p; exact install_at t b cap
    · rename_i ne
      rcases (Bank.next _ _).mp bank with old|fresh
      · have := old.bounds (Nat.le_of_lt cap)
        rw [frame _ ne (old.separate cap (by decide)) (old.fresh cap) (by omega)]
        exact a.heads p old
      · rw [install_zero t b cap (.inl fresh)]
        exact (newest_outside h (Nat.le_of_lt hi) fun old => old.fresh cap fresh).symm
  · intro j hj
    by_cases eq : j = i
    · subst j; rw [install_link t b cap, a.heads _ b]
    · have jc : j < capacity := by omega
      rw [frame (link j) (Ne.symm (b.separate jc (d := 3) (by decide))) (mt link_inj.mp eq)
        (fun f => (Bank.separate ((Bank.next i _).mpr (.inr f)) jc (d := 3) (by decide)) rfl)
        (by unfold link addr; omega)]
      exact a.links _ (by omega)
  · intro j hj small
    by_cases eq : j = i
    · subst j; exact install_zero t b cap (.inr ⟨small, rfl⟩)
    · rw [frame _ (by omega) (by unfold link addr; omega) (by unfold Heads addr; omega) (by omega)]
      exact a.vars j (by omega) small

theorem reindex_spec (h : Input m n g) (le : k ≤ n) :
    Indexed m n k (reindex m k).1 ∧ (reindex m k).2 = min k 25000 := by
  induction k with
  | zero => exact ⟨.init _ _, rfl⟩
  | succ k ih =>
    obtain ⟨a, slots⟩ := ih (by omega)
    rw [reindex]
    dsimp only
    rw [slots]
    exact ⟨a.step h le, install_slots _ _ _⟩

end FormLang.Stage2.TermCompact
