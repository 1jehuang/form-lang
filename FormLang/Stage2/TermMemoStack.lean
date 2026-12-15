import FormLang.Stage2.TermMemo

/-!
# Rewrite continuations in word memory

`k` is the first free word on entry to `miss`. The three returns all go
through `result`, so they decrement the top *before* reading the dispatch tag.
The old `k` is recovered in `remember` even if an intervening rewrite has
replaced the cache slot or reused the dead part of the traversal frame.
-/
namespace FormLang.Stage2.TermMemo
open Isa

/-- The `miss` guard is not `k + 12 ≤ 2500000`. Its exact bound still
separates both frames from the cache, including on an unaligned stack. -/
structure Room (k : Nat) : Prop where
  base : 1600000 ≤ k
  guard : k < 2499994

theorem Room.bound {k} (h : Room k) : k+11 ≤ 2500004 ∧ k+12 < 2500100 := by
  have := h.guard; omega

/-- Only the live older continuations are protected. -/
def Keeps (k : Nat) (m t : Mem) := ∀ a, 1600000 ≤ a → a < k → t a = m a

theorem Keeps.refl (k m) : Keeps k m m := fun _ _ _ => rfl

theorem Keeps.trans {k m t u} (left : Keeps k m t) (right : Keeps k t u) : Keeps k m u :=
  fun a lo hi => (right a lo hi).trans (left a lo hi)

theorem Keeps.weaken {k j m t} (h : Keeps j m t) (le : k ≤ j) : Keeps k m t :=
  fun a lo hi => h a lo (Nat.lt_of_lt_of_le hi le)

/-- The six words at `k` survive right up to the commit. -/
def Saved (m : Mem) (k : Nat) (x : Key) :=
  readKey m k = x ∧ m (k+4) = index x.node ∧ m (k+5) = 7

def saveReturn (m : Mem) (k : Nat) (x : Key) : Mem :=
  upd (store5 m k x (index x.node)) (k+5) 7

/-- `tag` has already been loaded at `rewrite`. The load of `[node + 2]`
takes place *after* the first seven stores. -/
def save (m : Mem) (k : Nat) (x : Key) : Mem :=
  let t := saveReturn m k x
  let k := k + 6
  let t := upd t k (m x.node)
  let t := upd t (k+1) (t (x.node+2))
  let t := upd t (k+2) x.sub
  let t := upd t (k+3) x.cut
  let t := upd t (k+4) x.lift
  upd t (k+5) 5

theorem save_frame {k a} (m x) (h : a < k ∨ k+11 < a) : save m k x a = m a := by
  have h5 := store5_frame (p := k) (a := a) m x (index x.node) (by omega)
  simp only [save, saveReturn, upd]; grind

theorem save_left {k n} {x : Key} (m) (h : Room k) (px : Ptr n x.node) :
    save m k x (x.node+1) = m (x.node+1) := by
  have := h.bound
  have := px.range
  exact save_frame m x (by omega)

theorem save_saved (m k x) : Saved (save m k x) k x := by
  simp [Saved, save, saveReturn, readKey, store5, upd, Nat.add_assoc]

theorem Saved.kept {m t k x} (s : Saved m k x) (lo : 1600000 ≤ k) (h : Keeps (k+6) m t) :
    Saved t k x := by
  unfold Saved readKey at *
  rw [h k lo (by omega), h (k+1) (by omega) (by omega), h (k+2) (by omega) (by omega),
    h (k+3) (by omega) (by omega), h (k+4) (by omega) (by omega), h (k+5) (by omega) (by omega)]
  exact s

/-- A right request retains all the other registers, including `lift` in
substitution mode. Tag 4 is application, tags 2 and 3 bind in the body. -/
def rightKey (x : Key) (tag rhs : Nat) : Key :=
  ⟨rhs, x.sub, if tag = 4 then x.cut else x.cut+1, x.lift⟩

def dispatch (m : Mem) (top : Nat) := m (top-1)

def resumeRight (t : Mem) (top : Nat) : Key :=
  let k := top-1
  let p := t (k-4)
  let sub := t (k-3)
  let cut := t (k-2)
  let lift := t (k-1)
  ⟨p, sub, if t (k-5) = 4 then cut else cut+1, lift⟩

def leftDone (t : Mem) (top a : Nat) : Mem :=
  let k := top-1
  let t := upd t (k-4) a
  upd t (k-3) 6

def rightTop (top : Nat) := (top-1)-2

def internTop (top : Nat) := (top-1)-2

def memoTop (top : Nat) := (top-1)-5

theorem tops (k : Nat) : rightTop (k+12) = k+9 ∧ internTop (k+9) = k+6 ∧ memoTop (k+6) = k := by
  unfold rightTop internTop memoTop; omega

theorem left_frame {k i} (t a) (h : i < k+7 ∨ k+8 < i) : leftDone t (k+12) a i = t i := by
  simp only [leftDone, upd]; grind

/-- No restriction at all on the returned memo words. -/
theorem left_restore {m t k x n} (room : Room k) (px : Ptr n x.node)
    (keep : Keeps (k+12) (save m k x) t) :
    dispatch t (k+12) = 5 ∧ t (k+6) = m x.node ∧
    resumeRight t (k+12) = rightKey x (m x.node) (m (x.node+2)) := by
  have := room.base
  have := room.bound
  have := px.range
  have r : upd (saveReturn m k x) (k+6) (m x.node) (x.node+2) = m (x.node+2) := by
    rw [upd, ite_eq_right (by omega), saveReturn, upd, ite_eq_right (by omega)]
    exact store5_frame _ _ _ (by omega)
  change t (k+11) = 5 ∧ t (k+6) = m x.node ∧
    Key.mk (t (k+7)) (t (k+8)) (if t (k+6) = 4 then t (k+9) else t (k+9)+1) (t (k+10)) = _
  rw [keep (k+11) (by omega) (by omega), keep (k+6) (by omega) (by omega),
    keep (k+7) (by omega) (by omega), keep (k+8) (by omega) (by omega),
    keep (k+9) (by omega) (by omega), keep (k+10) (by omega) (by omega)]
  simp only [save, r]
  simp [rightKey, upd]

structure Triple where
  tag : Nat
  a : Nat
  b : Nat

def rightDone (u : Mem) (top b : Nat) : Triple :=
  let k := (top-1)-2
  ⟨u k, u (k+1), b⟩

theorem right_restore {t u k a} (b : Nat) (room : Room k)
    (keep : Keeps (k+9) (leftDone t (k+12) a) u) :
    dispatch u (k+9) = 6 ∧ rightDone u (k+9) b = ⟨t (k+6), a, b⟩ := by
  have := room.base
  change u (k+8) = 6 ∧ Triple.mk (u (k+6)) (u (k+7)) b = _
  rw [keep (k+8) (by omega) (by omega), keep (k+6) (by omega) (by omega),
    keep (k+7) (by omega) (by omega)]
  simp [leftDone, upd]

/-- `remember` really rereads the stack between stores. Treating this as a
single five-word publication is justified below, not built into the model. -/
def remember (m : Mem) (top node : Nat) : Mem :=
  let k := memoTop top
  let p := m (k+4)
  let m := upd m p (m k)
  let m := upd m (p+1) (m (k+1))
  let m := upd m (p+2) (m (k+2))
  let m := upd m (p+3) (m (k+3))
  upd m (p+4) node

theorem remember_eq {m k x n} (r : Nat) (h : Saved m k x) (room : Room k) (px : Ptr n x.node) :
    dispatch m (k+6) = 7 ∧ remember m (k+6) r = publish m x r := by
  obtain ⟨key, p, tag⟩ := h
  have := room.bound
  have := px.aligned.range
  simp only [readKey, Key.ext_iff] at key
  obtain ⟨hn, hs, hc, hl⟩ := key
  refine ⟨tag, ?_⟩
  unfold remember
  rw [(tops k).2.2]
  simp only [p, hn, publish, store5]
  have r1 : k+1 ≠ index x.node := by omega
  have r2 : k+2 ≠ index x.node := by omega
  have r3 : k+3 ≠ index x.node := by omega
  simp [upd, r1, r2, r3, show k+2 ≠ index x.node+1 by omega,
    show k+3 ≠ index x.node+1 by omega, show k+3 ≠ index x.node+2 by omega, hs, hc, hl]

/-- The protected prefix shrinks twice. In particular, beta reduction in
`intern` may overwrite even the old tag and the left child. -/
theorem nested_return {m t u v k x n a} (b r : Nat) (room : Room k) (px : Ptr n x.node)
    (left : Keeps (k+12) (save m k x) t) (right : Keeps (k+9) (leftDone t (k+12) a) u)
    (intern : Keeps (k+6) u v) :
    dispatch t (k+12) = 5 ∧ resumeRight t (k+12) = rightKey x (m x.node) (m (x.node+2)) ∧
    dispatch u (k+9) = 6 ∧ rightDone u (k+9) b = ⟨m x.node, a, b⟩ ∧
    dispatch v (k+6) = 7 ∧ remember v (k+6) r = publish v x r := by
  obtain ⟨l, tag, req⟩ := left_restore room px left
  obtain ⟨d, triple⟩ := right_restore b room right
  rw [tag] at triple
  have mid : Keeps (k+6) t (leftDone t (k+12) a) := fun _ _ hi => left_frame _ _ (by omega)
  have kept := (left.weaken (show k+6 ≤ k+12 by omega)).trans
    (mid.trans ((right.weaken (by omega)).trans intern))
  exact ⟨l, req, d, triple, remember_eq r ((save_saved m k x).kept room.base kept) room px⟩

end FormLang.Stage2.TermMemo
