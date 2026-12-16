import FormLang.Simd.VectorMixedFault

/-!
# Arbitrary path simulation and ECALL reflection

An induction on compact steps gives a non-stuttering simulation, also for
loop prefixes, without a source termination assumption. Conversely, in
`Program.reflect`, the decreasing measure is the number of *native* words
actually executed before an ECALL. Deterministic prefix cancellation rules
out halting inside a patch and the fault classification rules out reaching
ECALL from a stuck compact state. The only extra reverse hypothesis is
`ScalarRAM`, which restricts scalar indices, not contents or availability.
-/
namespace FormLang.Simd.VectorMixed
open Relocation VectorPatch

variable {α : Type} {f : Nat → α → Option (Nat × α)} {x y z : α}
  {i j q n m : Nat} {p : List Row} {rows : List (List Nat)} {cells code raw : List Nat}
  {e : Env} {s t : Machine} {out : Source}

/-- Unique continuation past a common finite prefix of a deterministic
execution ending without a normal successor. -/
theorem Path.factor (whole : Path f i x q z n) (stop : f q z = none) (pre : Path f i x j y m) :
    ∃ k, n = m+k ∧ Path f j y q z k := by
  induction pre generalizing n with
  | refl => exact ⟨_, (Nat.zero_add _).symm, whole⟩
  | step head _ ih =>
    cases whole with
    | refl => rw [stop] at head; contradiction
    | step first tail =>
      rw [first] at head
      cases head
      obtain ⟨k, eq, path⟩ := ih tail
      exact ⟨k, by omega, path⟩

theorem Path.stopped (path : Path f i x j y n) (stop : f i x = none) :
    j = i ∧ y = x ∧ n = 0 := by
  cases path with
  | refl => exact ⟨rfl, rfl, rfl⟩
  | step head => rw [stop] at head; contradiction

/-- A property solely of the compact program's reachable states. In
particular it is vacuous for scalar arithmetic and every vector operation. -/
def ScalarRAM (cells : List Nat) (i : Nat) (s : Source) : Prop :=
  ∀ j t n, Path (source cells) i s j t n → ∀ r, fetchRow cells j = some r → Addressed t r

theorem Program.simulate (h : Program p rows raw) (le : i ≤ p.length) (entry : Entry e i s)
    (path : Path (source rows.flatten) i (observe s) j out n) :
    j ≤ p.length ∧ (0 < n → 0 < j) ∧ ∃ t k, n ≤ k ∧
      Path (native e (patched p raw)) (offset p i) s (offset p j) t k ∧
      Entry e j t ∧ observe t = out := by
  generalize initial : observe s = x at path
  induction path generalizing s with
  | refl => exact ⟨le, by omega, s, 0, Nat.le_refl _, .refl, entry, initial⟩
  | @step pc x q y last z n first suffix ih =>
    subst x
    obtain ⟨pos, bound, u, k, nonzero, head, ready, same⟩ := h.step entry first
    obtain ⟨last_ok, positive, t, m, cost, tail, ok, eq⟩ :=
      ih bound ((entry_body pos).mpr ready) same
    refine ⟨last_ok, ?_, t, k+m, by omega, head.trans tail, ok, eq⟩
    cases n with
    | succ => exact fun _ => positive (by omega)
    | zero =>
      -- A zero-step suffix is the very boundary reached by the first step.
      cases suffix
      exact fun _ => pos

theorem Program.reflect (h : Program p rows raw) (le : i ≤ p.length) (entry : Entry e i s)
    (mem : ScalarRAM rows.flatten i (observe s))
    (path : Path (native e (patched p raw)) (offset p i) s q t n)
    (halt : fetch (patched p raw) q = some (.rv .ecall)) :
    q = offset p p.length ∧ ∃ k, k ≤ n ∧ Path (source rows.flatten) i (observe s) p.length (observe t) k := by
  have last : native e (patched p raw) q t = none := by rw [native, halt]; rfl
  induction n using Nat.strongRecOn generalizing i s with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | lt
    · have stop : native e (patched p raw) (offset p p.length) s = none := by
        rw [native, terminal h.scalar]; rfl
      obtain ⟨eq, rfl, _⟩ := path.stopped stop
      exact ⟨eq, 0, Nat.zero_le _, .refl⟩
    cases act : source rows.flatten i (observe s) with
    | none =>
      obtain ⟨_, _, _, _, _, fail, stuck⟩ := h.fault entry lt (mem _ _ _ .refl) act
      obtain ⟨_, pre⟩ := stuck.path
      obtain ⟨_, _, rest⟩ := path.factor last pre
      obtain ⟨eq, _, _⟩ := rest.stopped stuck.stuck
      rw [eq, stuck.instruction] at halt
      exact False.elim (fail.not_ecall (Option.some.inj halt))
    | some pair =>
      obtain ⟨j, y⟩ := pair
      obtain ⟨pos, bound, u, k, nonzero, pre, ready, same⟩ := h.step entry act
      subst y
      obtain ⟨m, cost, tail⟩ := path.factor last pre
      have safe : ScalarRAM rows.flatten j (observe u) := fun _ _ _ more =>
        mem _ _ _ (.step act more)
      obtain ⟨eq, count, small, sourceTail⟩ := ih m (by omega) bound ((entry_body pos).mpr ready) safe tail
      exact ⟨eq, _, by omega, .step act sourceTail⟩

end FormLang.Simd.VectorMixed
