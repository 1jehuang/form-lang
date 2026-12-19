import FormLang.Stage2.HostedProofOrder

/-! Successful implementation receipts, phrased on memory rather than
execution states so the same conclusions apply after a machine RET.
The image word is exactly the parser report on the last term job. This
does not assume or establish that the parser reports a true proposition. -/
namespace FormLang.Stage2.HostedProof
open SelfHost ProofDriver ProofJobs

/-- Only a successful return can license the recorded words: rejected
streams may already have written provisional values. -/
structure Receipts (h : RAM) (io : Ports) (out : RAM) : Prop where
  accepted : (ProofDriver.run h io).fault = none
  words : SameResults ((ProofDriver.run h io).seen.foldl (Guards.mark h io) (fun _ => 0)) out

variable {h m u : RAM} {io : Ports}

theorem Receipts.transfer (d : Receipts h io m) (same : SameResults m u) : Receipts h io u :=
  ⟨d.accepted,d.words.trans same⟩

private theorem destination (h : RAM) (io : Ports) (r : Nat) (js : List Job) (m : RAM) :
    js.foldl (Guards.mark h io) m (12020 + r) =
      if ∃ j ∈ js, j.kind = 5 ∧ parsed h io j (src j + 2) = r then
        Guards.classification h r else m (12020 + r) := by
  induction js generalizing m with
  | nil => simp
  | cons j js ih =>
    rw [List.foldl_cons, ih]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left]
    by_cases hit : ∃ j ∈ js, j.kind = 5 ∧ parsed h io j (src j + 2) = r
    · simp [hit]
    simp only [hit, or_false, ite_false]
    by_cases k : j.kind = 5
    · by_cases e : parsed h io j (src j + 2) = r
      · simp [Guards.mark, k, e]
      · simp [Guards.mark, k, e, Ne.symm e]
    · have n : 12020 + r ≠ 12016 := by omega
      by_cases q : j.kind = 3 <;> simp [Guards.mark, Isa.upd, k, q, n]

/-- A positive destination receipt requires both an actual destination
in the candidate and an affine job for that register. -/
theorem Receipts.written_iff (d : Receipts h io m) {r : Nat} (hr : r ≤ 26) :
    m (12020 + r) = 2 ↔ Guards.Written h (h 12002) (h 12003 / 4) r ∧
      ∃ j ∈ (ProofDriver.run h io).seen, j.kind = 5 ∧ parsed h io j (src j + 2) = r := by
  rw [d.words _ (by unfold ResultCell; omega), destination]
  split <;> simp_all only [Guards.classified, and_true, and_false, reduceCtorEq, iff_self]

private theorem imageResult (h : RAM) (io : Ports) (js : List Job) (m : RAM)
    (ord : ordered js = true) (zero : m 12016 = 0) :
    js.foldl (Guards.mark h io) m 12016 = 1 ↔
      ∃ j ∈ js, j.kind = 3 ∧ parsed h io j 524283 = 1 := by
  induction js generalizing m with
  | nil => simp [zero]
  | cons j js ih =>
    by_cases k : j.kind = 3
    · have last : js = [] := term_last (front := []) k ord
      subst js
      simp [Guards.mark, k]
    have keep : Guards.mark h io m j 12016 = 0 := by
      have n : 12016 ≠ 12020 + parsed h io j (src j + 2) := by omega
      by_cases a : j.kind = 5 <;> simp [Guards.mark, k, a, n, zero]
    rw [List.foldl_cons, ih _ (Bool.and_eq_true_iff.mp ord).2 keep]
    simp [List.mem_cons, or_and_right, exists_or, k]

theorem Receipts.image_iff (d : Receipts h io m) :
    m 12016 = 1 ↔ ∃ j ∈ (ProofDriver.run h io).seen,
      j.kind = 3 ∧ parsed h io j 524283 = 1 := by
  rw [d.words _ (.inl rfl)]
  exact imageResult h io _ _ (ProofDriver.consumed d.accepted).2.order rfl

end FormLang.Stage2.HostedProof
