import FormLang.Architecture.ServicePlatformConsole

/-! Finite read prefixes suffice to characterize successful queue cursors. -/
namespace FormLang.Architecture.ServicePlatformSerialCount
open ServicePlatformQueue ServiceFinish Backend.X64
open BootSerialReturn (thre)

def hits (lsr : Nat → Nat) (n : Nat) : Nat :=
  ((List.range n).filter (fun i => decide (thre (lsr i)))).length

private theorem step (lsr : Nat → Nat) (n : Nat) :
    hits lsr (n+1) = hits lsr n + if thre (lsr n) then 1 else 0 := by
  by_cases h : thre (lsr n) <;> simp [hits, List.range_succ, h]

private theorem mono {lsr : Nat → Nat} {i j : Nat} (le : i ≤ j) : hits lsr i ≤ hits lsr j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [step]; exact Nat.le_trans ih (Nat.le_add_right _ _)

private theorem gap {lsr : Nat → Nat} {n k : Nat}
    (miss : ∀ i < k, ¬ thre (lsr (n+i))) : hits lsr (n+k) = hits lsr n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc, step, ite_eq_right (miss k (by omega)), Nat.add_zero]
    exact ih (fun i lt => miss i (by omega))

private theorem one {lsr n B j} (p : poll lsr n B = some j) :
    hits lsr j = hits lsr n + 1 := by
  obtain ⟨k, _, rfl, ready, miss⟩ := poll_some_iff.mp p
  rw [step, ite_eq_left ready, gap miss]

theorem count {lsr B n bs j} (c : cursor lsr B n bs = some j) :
    hits lsr j = hits lsr n + bs.length := by
  unfold cursor at c
  induction bs generalizing n with
  | nil => cases Option.some.inj (show some n = some j from c); rfl
  | cons b bs ih =>
    rw [List.foldlM_cons] at c
    cases p : poll lsr n B <;> rw [p] at c
    · contradiction
    rename_i k
    rw [ih (n := k) c, one p, List.length_cons]
    omega

/-- The prefix length itself suffices as a common per-byte timeout. -/
private theorem enough {lsr : Nat → Nat} {n m : Nat} {bs : Receipt.Bytes}
    (le : m ≤ n) (h : hits lsr m + bs.length ≤ hits lsr n) :
    ∃ j, j ≤ n ∧ cursor lsr n m bs = some j := by
  induction bs generalizing m with
  | nil => exact ⟨m, le, rfl⟩
  | cons b bs ih =>
    rw [List.length_cons] at h
    have found : ∃ k, k ≤ n ∧ poll lsr m n = some k := by
      cases p : poll lsr m (n-m) with
      | none =>
        have eq := gap (poll_none_iff.mp p)
        rw [Nat.add_sub_of_le le] at eq
        omega
      | some k =>
        obtain ⟨i, lt, eq, ready, miss⟩ := poll_some_iff.mp p
        exact ⟨k, by omega, poll_some_iff.mpr ⟨i, by omega, eq, ready, miss⟩⟩
    obtain ⟨k, bound, p⟩ := found
    obtain ⟨j, endLe, c⟩ := ih bound (by rw [one p]; omega)
    refine ⟨j, endLe, ?_⟩
    rw [cursor, List.foldlM_cons, p]
    exact c

theorem completes (lsr : Nat → Nat) (n : Nat) (bs : Receipt.Bytes) :
    (∃ B j, j ≤ n ∧ cursor lsr B 0 bs = some j) ↔ bs.length ≤ hits lsr n := by
  constructor
  · rintro ⟨B, j, le, c⟩
    have h := mono (lsr := lsr) le
    rw [count c] at h
    omega
  · intro h
    exact ⟨n, enough (Nat.zero_le n) (by simpa [show hits lsr 0 = 0 from rfl] using h)⟩

theorem first {lsr B bs j} (c : cursor lsr B 0 bs = some j) (i : Nat) (lt : i < j) :
    hits lsr i < bs.length := by
  apply Nat.lt_of_not_ge
  intro h
  obtain ⟨C, k, le, d⟩ := (completes lsr i bs).mpr h
  have eq := same_ready (fun _ => Iff.rfl) c d
  omega

end FormLang.Architecture.ServicePlatformSerialCount
