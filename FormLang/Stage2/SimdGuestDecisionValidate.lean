import FormLang.Stage2.SimdGuestDecisionPlan
import FormLang.Stage2.SimdGuestPatchValidate

/-!
# Decide an entire vector reservation

Before `patch` the guest demands a full run of canonical fence rows,
consecutive *absolute* relocation entries, and native fence words. An
interior failure may already have invalidated map entries. The decision
reads the original cells because the map is provably disjoint from them.
-/
namespace FormLang.Stage2.SimdGuest.Decision

abbrev Slot (l : Layout) (u : Walk) (k : Nat) : Prop :=
  let src := u.src + 4*k
  src + 4 ≤ l.body ∧ u.mem src = 5 ∧ u.mem (src+1) = 0 ∧ u.mem (src+2) = 0 ∧
    u.mem (src+3) = 0 ∧ u.mem (l.table + (u.pc + k)) = 5248000 + u.rv + k - l.body ∧
    u.mem (u.rv + k) = 301990003

abbrev Reserved (l : Layout) (u : Walk) (w : Nat) : Prop := ∀ k < w, Slot l u k

/-- Marker `pc` belongs to the head. Only the following `extra` old
rows cease to be branch destinations, even in a reused buffer. -/
def eraseInterior (m : Memory) (pc extra : Nat) : Memory := fun a =>
  if 8900000 + pc < a ∧ a ≤ 8900000 + pc + extra then 0 else m a

namespace Validate
variable {l : Layout} {u : Walk} {s : St} {w k : Nat} {q : Quad}

private def scan (s : St) (k : Nat) : St :=
  let t := setReg s R.src (s.regs R.src + 4*k)
  let t := setReg t R.pc (s.regs R.pc + k)
  {setReg t R.i k with mem := eraseInterior s.mem (s.regs R.pc) k}

private theorem low (m : Memory) (pc k : Nat) {a : Nat} (lo : a < 8900000) :
    eraseInterior m pc k a = m a := ite_eq_right (by omega)

private theorem initial (s : St) : setReg s R.i 0 = scan s 0 := by
  apply NamedScalar.State.ext
  · funext r
    by_cases hp : r = R.pc
    · subst r; rfl
    by_cases hs : r = R.src
    · subst r; rfl
    simp only [scan, setReg, ite_eq_right hp, ite_eq_right hs]
  · funext a; exact (ite_eq_right (by omega : ¬(8900000 + s.regs R.pc < a ∧
      a ≤ 8900000 + s.regs R.pc + 0))).symm

private theorem extend (s : St) (k : Nat) :
    store (setReg (setReg (setReg (scan s k) R.i (k+1)) R.src (s.regs R.src + 4*k + 4))
      R.pc (s.regs R.pc + k + 1)) (8900000 + (s.regs R.pc + k + 1)) 0 = scan s (k+1) := by
  apply NamedScalar.State.ext
  · funext r
    by_cases hp : r = R.pc
    · subst r; rfl
    by_cases hs : r = R.src
    · subst r; change s.regs R.src + 4*k + 4 = s.regs R.src + 4*(k+1); omega
    by_cases hi : r = R.i
    · subst r; rfl
    simp only [scan, setReg, store, ite_eq_right hp, ite_eq_right hs, ite_eq_right hi]
  · funext a
    simp only [scan, setReg, store, Isa.upd, eraseInterior]
    repeat' first | rfl | split | omega

private abbrev Here (s : St) : Prop :=
  s.regs R.src + 4 ≤ s.regs R.body ∧ s.mem (s.regs R.src) = 5 ∧
    s.mem (s.regs R.src + 1) = 0 ∧ s.mem (s.regs R.src + 2) = 0 ∧
    s.mem (s.regs R.src + 3) = 0 ∧ s.mem (s.regs R.table + s.regs R.pc) =
      5248000 + s.regs R.rv + s.regs R.i - s.regs R.body ∧
    s.mem (s.regs R.rv + s.regs R.i) = 301990003

private theorem aligned (h : Live l u) (f : Matches l u s) (room : u.rv + w ≤ l.stop) (hk : k < w) :
    Here (scan (sized s q w) k) ↔ Slot l u k := by
  let m := eraseInterior s.mem (s.regs R.pc) k
  let a := s.regs R.src + 4*k
  change (a + 4 ≤ s.regs R.body ∧ m a = 5 ∧ m (a+1) = 0 ∧ m (a+2) = 0 ∧ m (a+3) = 0 ∧
    m (s.regs R.table + (s.regs R.pc+k)) = 5248000 + s.regs R.rv + k - s.regs R.body ∧
    m (s.regs R.rv+k) = 301990003) ↔ _
  unfold m a Slot
  rw [f.mem, f.pc, f.src, f.body, f.table, f.rv]
  by_cases whole : u.src + 4*k + 4 ≤ l.body
  · have := h.remaining
    have := h.bounds.live
    have := h.bounds.high
    have := h.bounds.separate
    simp (disch := omega) only [low]
  · simp [whole]

private theorem guard_eq {p : Cursor} {test : NamedControl.Test 22} {a b : Nat} {ok : Prop}
    [Decidable ok] (check : test.holds s = decide (a ≠ b))
    (tail : Run p s (if ok then B.validate.drop 7 else B.halt) s) :
    Run (.branch test Label.halt.bytes :: p) s
      (if a = b ∧ ok then B.validate.drop 7 else B.halt) s := by
  by_cases eq : a = b
  · simp only [eq, true_and]
    exact .no (check.trans (Patch.ne_false eq)) tail
  · rw [ite_eq_right (fun yes => eq yes.1)]
    exact .yes (l := .halt) (check.trans (decide_eq_true eq)) .refl

private theorem guards (s : St) :
    Run B.validate s (if Here s then B.validate.drop 7 else B.halt) s := by
  unfold Here
  by_cases room : s.regs R.src + 4 ≤ s.regs R.body
  · simp only [room, true_and]
    refine .no (decide_eq_false (Nat.not_lt.mpr room)) ?_
    iterate 5 refine guard_eq rfl ?_
    split
    · rename_i h; exact .no (Patch.ne_false h) .refl
    · rename_i h; exact .yes (l := .halt) (decide_eq_true h) .refl
  · rw [ite_eq_right (fun yes => room yes.1)]
    exact .yes (l := .halt) (decide_eq_true (Nat.lt_of_not_le room)) .refl

private theorem more (s : St) (k : Nat) (neq : k+1 ≠ s.regs R.width) :
    Run (B.validate.drop 7) (scan s k) B.validate (scan s (k+1)) := by
  refine .assign (.no (decide_eq_false neq) (.assign (.assign (.store (.jump (l := .validate) ?_)))))
  exact (extend s k).symm ▸ (Run.refl (p := B.validate) (s := scan s (k+1)))

private theorem last (s : St) (k : Nat) (eq : k+1 = s.regs R.width) :
    Run (B.validate.drop 7) (scan s k) B.patch (Patch.checked s) := by
  refine .assign (.yes (l := .patch) (decide_eq_true eq) ?_)
  change Run B.patch (setReg (scan s k) R.i (k+1)) B.patch
    (setReg (scan s (s.regs R.width-1)) R.i (s.regs R.width))
  rw [← eq, Nat.add_sub_cancel]
  exact .refl

private theorem loop (h : Live l u) (f : Matches l u s) (q : Quad)
    (room : u.rv + w ≤ l.stop) (k : Nat) (hk : k < w) :
    let t := sized s q w
    let rest := ∀ j, k ≤ j → j < w → Slot l u j
    (rest → Run B.validate (scan t k) B.patch (Patch.checked t)) ∧
    (¬rest → ∃ z, Run B.validate (scan t k) B.halt z ∧ Clear z.mem) := by
  let t := sized s q w
  have head := guards (scan t k)
  have eq : Here (scan t k) ↔ Slot l u k := aligned h f room hk
  by_cases yes : Slot l u k
  · rw [ite_eq_left (eq.mpr yes)] at head
    by_cases done : k+1 = w
    · refine ⟨fun _ => head.trans (last t k done), ?_⟩
      intro fail
      exact False.elim (fail (fun j lo hi => (show k = j by omega) ▸ yes))
    have step := head.trans (more t k done)
    obtain ⟨pass, reject⟩ := loop h f q room (k+1) (by omega)
    refine ⟨fun ok => step.trans (pass (fun j lo => ok j (by omega))), ?_⟩
    intro bad
    obtain ⟨z, path, clear⟩ := reject (by
      intro later
      apply bad
      intro j lo hi
      rcases Nat.eq_or_lt_of_le lo with rfl | lt
      · exact yes
      · exact later j lt hi)
    exact ⟨z, step.trans path, clear⟩
  · rw [ite_eq_right (mt eq.mp yes)] at head
    refine ⟨fun ok => False.elim (yes (ok k (Nat.le_refl _) hk)), fun _ => ⟨_, head, ?_⟩⟩
    apply h.status.frame
    intro a ha
    exact (low s.mem _ k (by omega : a < 8900000)).trans (congrFun f.mem a)
termination_by w - k

/-- On rejection this includes any interior marker writes made before
the first mismatch. On success it reaches the very first patch guard. -/
theorem reservation_path (h : Live l u) (f : Matches l u s) (q : Quad)
    (pos : 0 < w) (room : u.rv + w ≤ l.stop) :
    let t := sized s q w
    if Reserved l u w then Run B.span t B.patch (Patch.checked t)
    else ∃ z, Run B.span t B.halt z ∧ Clear z.mem := by
  let t := sized s q w
  have space : s.regs R.rv + w ≤ s.regs R.end := by rw [f.rv, f.stop]; exact room
  have first : Run B.span t B.validate (scan t 0) := by
    rw [← initial]
    exact .no (decide_eq_false (Nat.not_lt.mpr space)) (.assign (.label .refl))
  obtain ⟨pass, fail⟩ := loop h f q room 0 pos
  dsimp only
  split
  · rename_i ok; exact first.trans (pass fun j _ => ok j)
  · rename_i bad
    obtain ⟨z, path, clear⟩ := fail (fun good => bad (fun j => good j (Nat.zero_le _)))
    exact ⟨z, first.trans path, clear⟩

end Validate
end FormLang.Stage2.SimdGuest.Decision
