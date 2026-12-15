import FormLang.Stage2.TermCompactMark

/-!
# In-place forwarding and copying at `move`

The old `+3` links contain the marks on entry. `move` actually reads the
mutating memory and can fail a child-address check. `move_spec` proves that
all these checks pass, every forwarded row is the exact translated payload,
and future reads, globals and previously installed links are spared. In
particular, a destination that used to be a live source keeps its old link.
-/
namespace FormLang.Stage2.TermCompact
open Isa TermMemo

variable {m z t : Mem} {n g i j p k d : Nat}

/-- Count flags strictly before the cursor. `z` is a ghost snapshot of the
marked array. No implementation step below has access to this snapshot. -/
def rank (z : Mem) : Nat → Nat
  | 0 => 0
  | i+1 => if z (link i) = 0 then rank z i else rank z i + 1

theorem rank_bound (z : Mem) (i : Nat) : rank z i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => rw [rank]; split <;> omega

theorem rank_lt (f : Flag z i) (lt : i < j) : rank z i < rank z j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; rw [rank, ite_eq_right f]; omega
    · have := ih (by omega); rw [rank]; split <;> omega

theorem rank_inj (fi : Flag z i) (fj : Flag z j) : rank z i = rank z j ↔ i = j := by
  constructor
  · intro eq
    by_cases lt : i < j
    · have := rank_lt fi lt; omega
    by_cases gt : j < i
    · have := rank_lt fj gt; omega
    omega
  · intro eq; cases eq; rfl

theorem rank_onto (h : j < rank z n) : ∃ i, i < n ∧ Flag z i ∧ rank z i = j := by
  induction n with
  | zero => simp [rank] at h
  | succ n ih =>
    by_cases lt : j < rank z n
    · obtain ⟨i,hi,f,e⟩ := ih lt; exact ⟨i, by omega, f, e⟩
    · rw [rank] at h
      split at h
      · omega
      · exact ⟨n, by omega, by assumption, by omega⟩

def forward (z : Mem) (p : Nat) := addr (rank z ((p-2600000)/6))

theorem forward_addr (z i) : forward z (addr i) = addr (rank z i) := by
  unfold forward
  rw [show addr i - 2600000 = 6*i by unfold addr; omega, Nat.mul_div_cancel_left _ (by decide)]

def translate (z : Mem) (x : Data) :=
  if x.tag < 2 then x else {x with a := forward z x.a, b := forward z x.b}

/-- The two old addresses are both read before writing any fields. The
four guards are exactly the reject cases before `moved`. -/
def fields (t : Mem) (p : Nat) (x : Data) : Option Data :=
  if x.tag < 2 then some x else
  let a := t (x.a+3)
  let b := t (x.b+3)
  if a < 2600000 then none else
  if b < 2600000 then none else
  if a ≥ p then none else
  if b ≥ p then none else
  some {x with a, b}

/-- The free-index load deliberately comes *after* the first four stores.
The destination's `+3` and `+4` are not written as part of the copy. -/
def moved (t : Mem) (i p : Nat) (x : Data) : Mem :=
  let t := upd t (link i) p
  let t := upd t p x.tag
  let t := upd t (p+1) x.a
  let t := upd t (p+2) x.b
  upd t (p+5) (t (addr i+5))

def moveOne (i : Nat) (t : Mem) (p : Nat) : Option (Mem × Nat) :=
  if t (link i) = 0 then some (t,p) else
  (fields t p (row t i)).map fun x => (moved t i p x, p+6)

def move (z : Mem) : Nat → Option (Mem × Nat)
  | 0 => some (z,2600000)
  | i+1 => (move z i).bind fun (t,p) => moveOne i t p

/-- Source `+5` is undamaged even when the destination equals the source. -/
private theorem moved_eq (t i d x) : moved t i (addr d) x =
    upd (upd (upd (upd (upd t (link i) (addr d)) (addr d) x.tag)
      (addr d+1) x.a) (addr d+2) x.b) (addr d+5) (t (addr i+5)) := by
  unfold moved
  dsimp only
  congr 1
  simp only [upd, link, addr]; grind

theorem moved_link (t i d x j) : moved t i (addr d) x (link j) =
    if j = i then addr d else t (link j) := by
  rw [moved_eq]; simp only [upd, link, addr]; grind

theorem moved_low (t i d x) {a} (h : a < 2600000) :
    moved t i (addr d) x a = t a := by
  rw [moved_eq]; simp only [upd, link, addr]; grind

theorem moved_other (t i x) (ne : j ≠ d) : row (moved t i (addr d) x) j = row t j := by
  rw [moved_eq]
  ext <;> simp only [row, upd, link, addr] <;> grind

theorem moved_row (t i d x) : row (moved t i (addr d) x) d = {x with free := (row t i).free} := by
  rw [moved_eq]
  simp [row, upd]

/-- Prefix invariant of the ascending loop. `pending` explicitly guards
all later reads, not merely those we know in advance to be live. -/
structure Moving (m z : Mem) (k : Nat) (t : Mem) : Prop where
  low : ∀ a, a < 2600000 → t a = m a
  pending : ∀ i, k ≤ i → row t i = row m i
  marks : ∀ i, k ≤ i → t (link i) = z (link i)
  sent : ∀ i, i < k → Flag z i → t (link i) = addr (rank z i)
  copied : ∀ i, i < k → Flag z i → row t (rank z i) = translate z (row m i)

private theorem Moving.skip (a : Moving m z k t) (dead : z (link k) = 0) : Moving m z (k+1) t := by
  have prior (i) (hi : i < k+1) (f : Flag z i) : i < k := by
    have ne : i ≠ k := by intro eq; subst i; exact f dead
    omega
  exact ⟨a.low, fun _ h => a.pending _ (by omega), fun _ h => a.marks _ (by omega),
    fun i hi f => a.sent _ (prior i hi f) f, fun i hi f => a.copied _ (prior i hi f) f⟩

theorem translate_free (z x) : (translate z x).free = x.free := by
  unfold translate; split <;> rfl

private theorem Moving.copy (a : Moving m z k t) :
    Moving m z (k+1) (moved t k (addr (rank z k)) (translate z (row m k))) := by
  refine ⟨fun _ h => (moved_low _ _ _ _ h).trans (a.low _ h), ?_, ?_, ?_, ?_⟩
  · intro i hi
    have := rank_bound z k
    rw [moved_other _ _ _ (by omega), a.pending i (by omega)]
  · intro i hi
    rw [moved_link, ite_eq_right (by omega), a.marks i (by omega)]
  · intro i hi f
    rw [moved_link]; split
    · subst i; rfl
    · exact a.sent _ (by omega) f
  · intro i hi f
    by_cases eq : i = k
    · subst i
      rw [moved_row, a.pending k (Nat.le_refl _)]
      exact Data.ext rfl rfl rfl (translate_free z (row m k)).symm
    · have lt : i < k := by omega
      rw [moved_other _ _ _ (Nat.ne_of_lt (rank_lt f lt)), a.copied i lt f]

/-- Closure and strict rank growth force the guest's four pointer tests.
Even if the two children alias, both lookups use the old forwarding word. -/
private theorem Moving.fields_ok (a : Moving m z k t) (h : Input m n g) (hk : k < n)
    (children : ∀ i, Edge m k i → Flag z i) :
    fields t (addr (rank z k)) (row t k) = some (translate z (row m k)) := by
  rw [a.pending k (Nat.le_refl _)]
  unfold fields translate
  by_cases leaf : (row m k).tag < 2
  · simp [leaf]
  have big := Nat.le_of_not_lt leaf
  obtain ⟨i,j,hi,hj,ei,ej⟩ := h.older k hk big
  have fi := children i ⟨big, .inl ei⟩
  have fj := children j ⟨big, .inr ej⟩
  have ai : t (addr i+3) = addr (rank z i) := a.sent i hi fi
  have aj : t (addr j+3) = addr (rank z j) := a.sent j hj fj
  have li := addr_lt.mpr (rank_lt fi hi)
  have lj := addr_lt.mpr (rank_lt fj hj)
  simp [leaf, ei, ej, ai, aj, forward_addr, Nat.not_le_of_lt li, Nat.not_le_of_lt lj,
    show ¬ addr (rank z i) < 2600000 by unfold addr; omega,
    show ¬ addr (rank z j) < 2600000 by unfold addr; omega]

/-- Exact returned pointer `p`, readback of the copied prefix and links,
and no fail-stop along the way. -/
theorem move_spec (h : Input m n g) (hk : k ≤ n) :
    let z := mark m n g
    ∃ t, move z k = some (t, addr (rank z k)) ∧ Moving m z k t := by
  let z := mark m n g
  obtain ⟨links, flags⟩ := mark_spec h
  induction k with
  | zero =>
    exact ⟨z, rfl, fun _ lo => links.low lo, fun i _ => links.row i,
      fun _ _ => rfl, fun _ lt => by omega, fun _ lt => by omega⟩
  | succ k ih =>
    obtain ⟨t, run, a⟩ := ih (by omega)
    have markeq := a.marks k (Nat.le_refl _)
    by_cases dead : z (link k) = 0
    · refine ⟨t, ?_, a.skip dead⟩
      change move z (k+1) = some (t, addr (rank z (k+1)))
      rw [move, run, rank, ite_eq_left dead]
      exact ite_eq_left (markeq.trans dead)
    · have descendants (i) (e : Edge m k i) : Flag z i := by
        exact (flags i (Nat.lt_trans (h.edge_lt hk e) hk)).mpr (.child ((flags k hk).mp dead) e)
      have fieldsEq := a.fields_ok h hk descendants
      refine ⟨_, ?_, a.copy⟩
      change move z (k+1) = some (_, addr (rank z (k+1)))
      rw [move, run, rank, ite_eq_right dead]
      change moveOne k t (addr (rank z k)) = _
      rw [moveOne, markeq, ite_eq_right dead, fieldsEq]
      simp [z, addr, Nat.mul_add, Nat.add_assoc]

end FormLang.Stage2.TermCompact
