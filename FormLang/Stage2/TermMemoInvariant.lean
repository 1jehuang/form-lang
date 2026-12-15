import FormLang.Stage2.TermMemoStack

/-!
# Stable facts across writes, allocations and nested memo operations

The growing prefix can include *new* pointers. Thus the invariant ranges even
over all prospective, not-yet-allocated keys. This is stronger than agreement
on the currently allocated keys, which by itself would not prevent stale hits.
There is no monotonicity assumption across collection: every new epoch starts
with `Sound.cold` on arbitrary memory and an arbitrary new completion relation.
-/
namespace FormLang.Stage2.TermMemo

structure World where
  len : Nat
  mem : Mem

/-- Only the triple and the cached maximum free index of old nodes are
immutable. Links, bucket heads and all other words are deliberately omitted. -/
structure Old (s t : World) : Prop where
  grow : s.len ≤ t.len
  same : ∀ p, Ptr s.len p → ∀ d, d ≤ 2 ∨ d = 5 → t.mem (p+d) = s.mem (p+d)

theorem Old.refl (s) : Old s s := ⟨Nat.le_refl _, fun _ _ _ _ => rfl⟩

theorem Old.trans {s t u} (a : Old s t) (b : Old t u) : Old s u :=
  ⟨Nat.le_trans a.grow b.grow, fun p hp d hd =>
    (b.same p (hp.mono a.grow) d hd).trans (a.same p hp d hd)⟩

theorem Old.tag {s t p} (h : Old s t) (hp : Ptr s.len p) : t.mem p = s.mem p :=
  h.same _ hp 0 (by decide)

theorem Old.below {s : World} {m : Mem} (h : ∀ a, 2600000 ≤ a → m a = s.mem a) :
    Old s {s with mem := m} :=
  ⟨Nat.le_refl _, fun _ hp _ _ => h _ (Nat.le_trans hp.range.1 (Nat.le_add_right ..))⟩

abbrev Completion := World → Key → Nat → Prop

/-- The only requirement on completed rewrite facts, independent of their
meaning, when extending the heap without relocation. -/
def Stable (R : Completion) := ∀ ⦃s t x r⦄, Old s t → Key.Valid x s.len → Ptr s.len r →
  R s x r → R t x r

/-- Every hit, including on an as-yet unused address, must have a completed
source with all pointers in the current heap. -/
def Sound (R : Completion) (s : World) := ∀ ⦃x r⦄, Ptr capacity x.node →
  lookup s.mem x = some r → Key.Valid x s.len ∧ Ptr s.len r ∧ R s x r

theorem Ptr.possible {n p} (h : Ptr n p) : Ptr capacity p := by
  obtain ⟨i, _, cap, rfl⟩ := h
  exact ⟨i, cap, cap, rfl⟩

theorem Sound.cold (R n m) : Sound R ⟨n, TermMemo.cold m⟩ := by
  intro x r hp hit
  rw [cold_empty m hp] at hit
  contradiction

theorem Sound.hit {R s x r} (h : Sound R s) (hp : Ptr s.len x.node)
    (hit : lookup s.mem x = some r) : Key.Valid x s.len ∧ Ptr s.len r ∧ R s x r :=
  h hp.possible hit

theorem Sound.no_future_hit {R s x i} (h : Sound R s) (e : x.node = addr i)
    (future : s.len ≤ i) (cap : i < capacity) : lookup s.mem x = none := by
  apply Option.eq_none_iff_forall_ne_some.mpr
  intro r hit
  obtain ⟨j, hj, _, eq⟩ := (h ⟨i, cap, cap, e⟩ hit).1.node
  unfold addr at *; omega

/-- Arbitrary non-memo work may allocate or change a hash chain, but must
not write the memo or live continuations. -/
structure Progress (k : Nat) (s t : World) : Prop extends Old s t where
  keeps : Keeps k s.mem t.mem

structure Other (k : Nat) (s t : World) : Prop extends Progress k s t where
  cache : ∀ a, 2500100 ≤ a → a < 2598404 → t.mem a = s.mem a

theorem Progress.refl (k s) : Progress k s s := ⟨.refl _, .refl _ _⟩

theorem Progress.trans {k s t u} (h : Progress k s t) (j : Progress k t u) : Progress k s u :=
  ⟨h.toOld.trans j.toOld, h.keeps.trans j.keeps⟩

theorem Progress.weaken {k j s t} (h : Progress k s t) (le : j ≤ k) : Progress j s t :=
  ⟨h.toOld, h.keeps.weaken le⟩

theorem Other.stack {s : World} {m : Mem} {k}
    (h : ∀ a, a < k ∨ 2500100 ≤ a → m a = s.mem a) : Other k s {s with mem := m} :=
  ⟨⟨.below (fun a hi => h a (.inr (by omega))), fun a _ lo => h a (.inl lo)⟩,
    fun a hi _ => h a (.inr hi)⟩

theorem Other.save {k} (room : Room k) (s : World) (x) :
    Other k s {s with mem := TermMemo.save s.mem k x} := by
  have := room.bound
  exact .stack fun _ h => save_frame _ _ (by omega)

theorem Other.left {k} (room : Room k) (s : World) (a) :
    Other (k+6) s {s with mem := leftDone s.mem (k+12) a} := by
  have := room.bound
  exact .stack fun _ h => left_frame _ _ (by omega)

theorem Sound.other {s t R k} (ok : Sound R s) (st : Stable R) (h : Other k s t) : Sound R t := by
  intro x r hp hit
  have := hp.aligned.range
  rw [lookup_congr (m := s.mem) (fun _ lo hi => h.cache _ (by omega) (by omega))] at hit
  obtain ⟨valid, ptr, fact⟩ := ok hp hit
  exact ⟨valid.mono h.grow, ptr.mono h.grow, st h.toOld valid ptr fact⟩

def commit (s : World) (x : Key) (r : Nat) : World := {s with mem := publish s.mem x r}

theorem commit_progress {k s x n} (room : Room k) (hp : Ptr n x.node) (r) :
    Progress k s (commit s x r) := by
  have := room.bound
  have := hp.aligned.range
  exact ⟨Old.below (fun _ hi => store5_frame _ _ _ (by omega)),
    fun _ _ lo => store5_frame _ _ _ (by omega)⟩

/-- Given a *completed* result (never a presumed fact about a hit), the
actual ordered stores preserve soundness for every key, even colliding keys. -/
theorem Sound.commit {s R x r} (ok : Sound R s) (st : Stable R) (valid : Key.Valid x s.len)
    (ptr : Ptr s.len r) (done : R s x r) : Sound R (TermMemo.commit s x r) := by
  have := valid.node.aligned.range
  have old : Old s (TermMemo.commit s x r) := .below fun _ hi => store5_frame _ _ _ (by omega)
  intro y v py hit
  change lookup (publish s.mem x r) y = some v at hit
  rw [lookup_publish valid.node py] at hit
  split at hit
  · split at hit
    · rename_i eq
      cases eq
      cases hit
      exact ⟨valid, ptr, st old valid ptr done⟩
    · contradiction
  · obtain ⟨key, value, fact⟩ := ok py hit
    exact ⟨key, value, st old key value fact⟩

end FormLang.Stage2.TermMemo
