import FormLang.Sys.KResidentReviewList
import FormLang.Sys.KResidentReviewRejection
import FormLang.Architecture.ServiceResidentReviewPaid

namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident Sys.KResident.Review
open Sys.KServiceRecovery (Job)

/-- A successful review gives each owner exactly its paid frames, in submission order. -/
theorem projected {m fs xs n} (ok : apply? m fs xs = some (n, true)) (i : Nat) :
    ∃ log, Rate.Trace i (view m i) log (view n i) ∧ AllPaid log ∧
      (log.filterMap granted).map Job.f = fs.filter (fun f => i == f.owner) := by
  induction fs generalizing m xs with
  | nil =>
    cases xs <;> simp [apply?] at ok
    subst n
    exact ⟨[], .nil _, .nil, rfl⟩
  | cons f fs ih =>
    obtain ⟨u, ys, head, tail, _, hd, tl, bits⟩ := apply_split ok
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.mp bits.symm
    obtain ⟨log, trace, paid, frames⟩ := ih tl
    by_cases eq : i = f.owner
    · subst i
      rw [view_self] at trace
      obtain ⟨j, r, frame, _, step⟩ := Review.approved hd
      refine ⟨_, .cons step trace, .cons paid, ?_⟩
      simp [granted, frame, frames]
    · rw [view_other eq] at trace
      exact ⟨log, trace, paid, by simpa [eq] using frames⟩

#print axioms projected
end FormLang.Architecture.ServiceResident.Grant
