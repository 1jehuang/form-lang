import FormLang.Architecture.ServiceResidentGrantLane
import FormLang.Architecture.ServiceResidentGrantShorten

/-! Resident RX projection only. No authentication or physical delivery is inferred. -/
namespace FormLang.Architecture.ServiceResident.Grant
open Sys.KResident
open Sys.KServiceRecovery (Job price)

theorem Lane.prefix_at {input output h bs es u rx i a xs z} (l : Lane h bs i a xs z)
    (s : Session input output h bs es u) (cut : ∃ tail, input = rx ++ tail) :
    Posting i a xs z (Charge.ledger rx) := by
  have c := chain l.steps l.live
  rw [l.start] at c
  have wire := l.sent
  rw [← owners s i] at wire
  obtain ⟨done, rest, jobs, m⟩ := covered s.history c wire
  obtain ⟨more, eq⟩ := Grant.prefix s cut
  rw [← l.start, eq, owned, List.filter_append] at m
  obtain ⟨paid, later, split, matched⟩ := m.cut
  exact posting l.steps (rest := later ++ rest) (by rw [jobs, split, List.append_assoc]) matched

theorem Lane.matched {input output h bs es u i a xs z} (l : Lane h bs i a xs z)
    (s : Session input output h bs es u)
    (all : (xs.filterMap granted).map Job.f =
      ((bs.flatMap Batch.submitted).filter fun f => i == f.owner)) :
    Matched a.account (owned i es) (xs.filterMap granted) := by
  have c := chain l.steps l.live
  rw [l.start] at c ⊢
  exact match_lane s.history c ((owners s i).trans all.symm)

#print axioms Lane.prefix_at
#print axioms Lane.matched
end FormLang.Architecture.ServiceResident.Grant
