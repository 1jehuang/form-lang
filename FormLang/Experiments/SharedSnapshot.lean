/-
G21 experiment: reference-counted shared immutable snapshot roots.

Assumptions (explicit):
* Storage is a map `Nat → Option Cell`; `fresh` is a caller-supplied address
  that must be unallocated (fresh storage assumption, checked, else failure).
* A snapshot root holds an immutable payload (a list) and a refcount.
* `freeze` allocates one root at `fresh` (cost 1), independent of payload size.
* `fork` increments the refcount of an existing live root (cost 1).
* `release` decrements; at refcount 1 the root is freed (cost 1).
* Failures: freeze on a used address, fork/release on a missing root.
* Costs count successful root operations only. They exclude address search,
  payload construction (including path copying), and final recursive destruction.
  These are not bounds on elapsed time or on the cost of implementing the map.
-/
namespace FormLang.Experiments.SharedSnapshot

structure Cell where
  payload : List Nat
  rc : Nat

abbrev Store := Nat → Option Cell

inductive Err | notFresh | missing
  deriving DecidableEq, Repr

def setAt (s : Store) (a : Nat) (c : Option Cell) : Store :=
  fun b => if b = a then c else s b

/-- Result: new store and cost. -/
def freeze (s : Store) (fresh : Nat) (p : List Nat) : Except Err (Store × Nat) :=
  match s fresh with
  | some _ => .error .notFresh
  | none => .ok (setAt s fresh (some ⟨p, 1⟩), 1)

def fork (s : Store) (r : Nat) : Except Err (Store × Nat) :=
  match s r with
  | none => .error .missing
  | some c => .ok (setAt s r (some ⟨c.payload, c.rc + 1⟩), 1)

def release (s : Store) (r : Nat) : Except Err (Store × Nat) :=
  match s r with
  | none => .error .missing
  | some c =>
    if c.rc ≤ 1 then .ok (setAt s r none, 1)
    else .ok (setAt s r (some ⟨c.payload, c.rc - 1⟩), 1)

/-! Payload-size-independent root operation counts -/

theorem freeze_cost (s : Store) (a : Nat) (p : List Nat) (s' : Store) (k : Nat)
    (h : freeze s a p = .ok (s', k)) : k = 1 := by
  unfold freeze at h; split at h <;> cases h; rfl

theorem fork_cost (s : Store) (r : Nat) (s' : Store) (k : Nat)
    (h : fork s r = .ok (s', k)) : k = 1 := by
  unfold fork at h; split at h <;> cases h; rfl

theorem release_cost (s : Store) (r : Nat) (s' : Store) (k : Nat)
    (h : release s r = .ok (s', k)) : k = 1 := by
  unfold release at h; split at h
  · cases h
  · split at h <;> cases h <;> rfl

/-! Failure conditions -/

theorem freeze_fails_used (s : Store) (a : Nat) (p : List Nat) (c : Cell)
    (h : s a = some c) : freeze s a p = .error .notFresh := by
  simp [freeze, h]

theorem fork_fails_missing (s : Store) (r : Nat) (h : s r = none) :
    fork s r = .error .missing := by simp [fork, h]

theorem release_fails_missing (s : Store) (r : Nat) (h : s r = none) :
    release s r = .error .missing := by simp [release, h]

/-! Sharing: fork preserves the same payload (no copy) and bumps rc. -/

theorem fork_shares (s : Store) (r : Nat) (c : Cell) (h : s r = some c) :
    fork s r = .ok (setAt s r (some ⟨c.payload, c.rc + 1⟩), 1) := by
  simp [fork, h]

theorem fork_payload (s s' : Store) (r k : Nat) (c : Cell) (h : s r = some c)
    (hf : fork s r = .ok (s', k)) : ∃ c', s' r = some c' ∧ c'.payload = c.payload ∧ c'.rc = c.rc + 1 := by
  rw [fork_shares s r c h] at hf; cases hf
  exact ⟨⟨c.payload, c.rc + 1⟩, by simp [setAt], rfl, rfl⟩

/-! Isolation: operations never touch other addresses. -/

theorem freeze_isolated (s s' : Store) (a b k : Nat) (p : List Nat) (hb : b ≠ a)
    (h : freeze s a p = .ok (s', k)) : s' b = s b := by
  unfold freeze at h; split at h <;> cases h; simp [setAt, hb]

theorem fork_isolated (s s' : Store) (r b k : Nat) (hb : b ≠ r)
    (h : fork s r = .ok (s', k)) : s' b = s b := by
  unfold fork at h; split at h <;> cases h; simp [setAt, hb]

theorem release_isolated (s s' : Store) (r b k : Nat) (hb : b ≠ r)
    (h : release s r = .ok (s', k)) : s' b = s b := by
  unfold release at h; split at h
  · cases h
  · split at h <;> cases h <;> simp [setAt, hb]

/-- Releasing a forked root restores the original payload/rc (shared root survives). -/
theorem fork_release_payload (s : Store) (r : Nat) (c : Cell) (h : s r = some c) (hrc : 1 ≤ c.rc) :
    (do let (s1, _) ← fork s r; let (s2, _) ← release s1 r; pure (s2 r)) =
      (Except.ok (some ⟨c.payload, c.rc⟩) : Except Err (Option Cell)) := by
  have : c.rc ≠ 0 := by omega
  simp [fork, release, h, setAt, bind, Except.bind, pure, Except.pure, this]

/-! Validity concerns live counts, not ownership of external handles. -/

def Valid (s : Store) : Prop := ∀ a c, s a = some c → 0 < c.rc

private theorem valid_setAt {s : Store} (hs : Valid s) (a : Nat) (v : Option Cell)
    (hv : ∀ c : Cell, v = some c → 0 < c.rc) : Valid (setAt s a v) := by
  intro b c h
  unfold setAt at h
  split at h
  · exact hv c h
  · exact hs b c h

theorem freeze_valid {s t : Store} {a k : Nat} {p : List Nat} (hs : Valid s)
    (h : freeze s a p = .ok (t, k)) : Valid t := by
  unfold freeze at h
  split at h <;> cases h
  apply valid_setAt hs
  intro c hc
  cases hc
  exact Nat.zero_lt_succ _

theorem fork_valid {s t : Store} {r k : Nat} (hs : Valid s)
    (h : fork s r = .ok (t, k)) : Valid t := by
  unfold fork at h
  split at h <;> cases h
  apply valid_setAt hs
  intro c hc
  cases hc
  exact Nat.zero_lt_succ _

theorem release_valid {s t : Store} {r k : Nat} (hs : Valid s)
    (h : release s r = .ok (t, k)) : Valid t := by
  unfold release at h
  split at h
  · cases h
  · split at h <;> cases h
    · exact valid_setAt hs _ _ (by simp)
    · apply valid_setAt hs
      intro c hc
      cases hc
      simp only
      omega

/-! Path copying at the root boundary. `edit` is pure (for example, `List.set`
copies the prefix to an updated element). We model values, not pointer identity. -/

/-- Move one reference to a new root. Check freshness before dropping the old
reference, so even a sole owner cannot reuse its own address. -/
def detach (s : Store) (r fresh : Nat) (edit : List Nat → List Nat) :
    Except Err (Store × Nat) := do
  let some c := s r | throw .missing
  let (s₁, k₁) ← freeze s fresh (edit c.payload)
  let (s₂, k₂) ← release s₁ r
  pure (s₂, k₁ + k₂)

/-- Fork a handle, then move just that handle to the edited root. -/
def forkUpdate (s : Store) (r fresh : Nat) (edit : List Nat → List Nat) :
    Except Err (Store × Nat) := do
  let (s₁, k₁) ← fork s r
  let (s₂, k₂) ← detach s₁ r fresh edit
  pure (s₂, k₁ + k₂)

theorem detach_valid {s t : Store} {r a k : Nat} {edit : List Nat → List Nat}
    (hs : Valid s) (h : detach s r a edit = .ok (t, k)) : Valid t := by
  cases hr : s r with
  | none => simp [detach, hr] at h
  | some c =>
    cases hf : freeze s a (edit c.payload) with
    | error e => simp [detach, hr, hf, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨u, i⟩ := pair
      cases hl : release u r with
      | error e => simp [detach, hr, hf, hl, bind, Except.bind] at h
      | ok pair =>
        obtain ⟨v, j⟩ := pair
        simp [detach, hr, hf, hl, bind, Except.bind, pure, Except.pure] at h
        exact h.1 ▸ release_valid (freeze_valid hs hf) hl

theorem forkUpdate_valid {s t : Store} {r a k : Nat} {edit : List Nat → List Nat}
    (hs : Valid s) (h : forkUpdate s r a edit = .ok (t, k)) : Valid t := by
  cases hf : fork s r with
  | error e => simp [forkUpdate, hf, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨u, i⟩ := pair
    cases hd : detach u r a edit with
    | error e => simp [forkUpdate, hf, hd, bind, Except.bind] at h
    | ok pair =>
      obtain ⟨v, j⟩ := pair
      simp [forkUpdate, hf, hd, bind, Except.bind, pure, Except.pure] at h
      exact h.1 ▸ detach_valid (fork_valid hs hf) hd

/-- The only net change is one new root. Three root operations: fork, freeze,
release. No restriction on the size or computation cost of `edit`. -/
theorem forkUpdate_exact (s : Store) (r a : Nat) (c : Cell) (edit : List Nat → List Nat)
    (hr : s r = some c) (hc : 0 < c.rc) (ha : s a = none) :
    forkUpdate s r a edit = .ok (setAt s a (some ⟨edit c.payload, 1⟩), 3) := by
  have ne : r ≠ a := by intro e; subst a; simp [hr] at ha
  simp [forkUpdate, fork, detach, freeze, release, setAt, hr, ha, ne, Ne.symm ne,
    Nat.ne_of_gt hc, bind, Except.bind, pure, Except.pure]
  funext b
  by_cases hb : b = r
  · simp [setAt, hb, hr, ne]
  · simp [setAt, hb]

theorem forkUpdate_isolated (s : Store) (r a : Nat) (c : Cell) (edit : List Nat → List Nat)
    (hs : Valid s) (hr : s r = some c) (ha : s a = none) :
    ∃ t, forkUpdate s r a edit = .ok (t, 3) ∧ Valid t ∧ t r = some c ∧
      t a = some ⟨edit c.payload, 1⟩ ∧ ∀ b, b ≠ a → t b = s b := by
  have h := forkUpdate_exact s r a c edit hr (hs r c hr) ha
  have ne : r ≠ a := by intro e; subst a; simp [hr] at ha
  refine ⟨_, h, forkUpdate_valid hs h, ?_, ?_, ?_⟩
  · simp [setAt, ne, hr]
  · simp [setAt]
  · intro b hb; simp [setAt, hb]

/-- For an in-bounds list edit, the new snapshot reads back the replacement
at exactly the selected position and agrees with the old snapshot elsewhere. -/
theorem forkUpdate_set (s : Store) (r a i x : Nat) (c : Cell)
    (hs : Valid s) (hr : s r = some c) (ha : s a = none) (hi : i < c.payload.length) :
    ∃ t p, forkUpdate s r a (fun xs => xs.set i x) = .ok (t, 3) ∧
      t r = some c ∧ t a = some ⟨p, 1⟩ ∧
      ∀ j : Nat, p[j]? = if i = j then some x else c.payload[j]? := by
  obtain ⟨t, h, _, old, fresh, _⟩ :=
    forkUpdate_isolated s r a c (fun xs => xs.set i x) hs hr ha
  refine ⟨t, c.payload.set i x, h, old, fresh, ?_⟩
  intro j
  simp [List.getElem?_set, hi]

theorem forkUpdate_fails_missing (s : Store) (r a : Nat) (edit : List Nat → List Nat)
    (hr : s r = none) : forkUpdate s r a edit = .error .missing := by
  simp [forkUpdate, fork, hr, bind, Except.bind]

theorem forkUpdate_fails_used (s : Store) (r a : Nat) (c d : Cell) (edit : List Nat → List Nat)
    (hr : s r = some c) (ha : s a = some d) : forkUpdate s r a edit = .error .notFresh := by
  by_cases ne : a = r <;>
    simp [forkUpdate, fork, detach, freeze, setAt, ne, hr, ha, bind, Except.bind]

/-! Regression example: freeze a large payload, fork, release twice. -/

def empty : Store := fun _ => none

theorem empty_valid : Valid empty := by simp [Valid, empty]

def scenario : Except Err (Option Nat × Nat) := do
  let (s1, k1) ← freeze empty 7 (List.range 1000)
  let (s2, k2) ← fork s1 7
  let (s3, k3) ← release s2 7
  let rcMid := (s3 7).map (·.rc)
  let (s4, k4) ← release s3 7
  let _ := s4
  pure (rcMid, k1 + k2 + k3 + k4)

def scenarioOk : Bool :=
  match scenario with
  | .ok (some 1, 4) => true
  | _ => false

example : scenarioOk = true := by decide

example : (do let (s1, _) ← freeze empty 7 [1]; freeze s1 7 [2]).toOption.isNone = true := by
  decide

/-! Update variants: edit an interior element, extend an already shared empty
payload, and reject both kinds of occupied destination. -/

example : (do
    let (s, _) ← freeze empty 4 [10, 20, 30]
    let (t, k) ← forkUpdate s 4 9 (fun xs => xs.set 1 99)
    pure (t 4, t 9, k)) =
    (Except.ok (some ⟨[10, 20, 30], 1⟩, some ⟨[10, 99, 30], 1⟩, 3) :
      Except Err (Option Cell × Option Cell × Nat)) := by rfl

example : (do
    let (s, _) ← freeze empty 8 []
    let (u, _) ← fork s 8
    let (t, _) ← forkUpdate u 8 2 (7 :: ·)
    let (v, _) ← release t 2
    pure (v 8, v 2)) =
    (Except.ok (some ⟨[], 2⟩, none) : Except Err (Option Cell × Option Cell)) := by rfl

example : (do
    let (s, _) ← freeze empty 1 [5]
    forkUpdate s 1 1 (6 :: ·)) = .error .notFresh := by rfl

example : (do
    let (s, _) ← freeze empty 1 [5]
    let (u, _) ← freeze s 2 [8]
    forkUpdate u 1 2 (6 :: ·)) = .error .notFresh := by rfl

end FormLang.Experiments.SharedSnapshot
