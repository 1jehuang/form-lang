import FormLang.Sys.KResidentReviewAccepted
import FormLang.Sys.KResidentReviewPoint

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

private theorem apply_present {m fs xs n bit i} (ok : apply? m fs xs = some (n, bit))
    (present : (m.lookup i).isSome) : (n.lookup i).isSome := by
  induction fs generalizing m xs bit with
  | nil =>
    cases xs <;> simp [apply?] at ok
    exact ok.1 ▸ present
  | cons f fs ih =>
    obtain ⟨u, ys, _, _, _, _, tl, _⟩ := apply_split ok
    apply ih tl
    apply List.lookup_isSome_iff.mpr
    by_cases eq : i = f.owner
    · exact ⟨(f.owner, u), List.mem_cons_self, beq_iff_eq.mpr eq⟩
    obtain ⟨p, mem, key⟩ := List.lookup_isSome_iff.mp present
    refine ⟨p, List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨mem, ?_⟩), key⟩
    simpa [← beq_iff_eq.mp key] using eq

/-- An approved prefix preserves slot presence in the principal-indexed projected book. -/
theorem domain {h s m xs u n} (ok : Approved h s m xs u n) (i : Nat) :
    (∃ a, m.lookup i = some a) → n.lookup i = some (view n i) := by
  induction ok with
  | nil =>
    rintro ⟨a, found⟩
    simp [view, found]
  | cons turn settled _ ih =>
    intro present
    obtain ⟨_, _, _, _, _, _, _, applied⟩ := round turn settled
    exact ih (Option.isSome_iff_exists.mp (apply_present applied
      (Option.isSome_iff_exists.mpr present)))

#print axioms domain
end FormLang.Architecture.ServiceResident.Grant.Restart
