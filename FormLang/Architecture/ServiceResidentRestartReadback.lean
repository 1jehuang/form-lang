import FormLang.Sys.KResidentReview

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- Presence concerns the decoded principal index, not authentication. -/
theorem present {hdr initial h m} (ok : start? hdr initial = some (h,m)) (i : Nat) :
    (∃ s, m.lookup i = some s) ↔ i ∈ owners h.enabled := by
  obtain ⟨valid, _, _, rows⟩ := start_iff.mp ok
  rw [← valid.ids, ← rows, ← Option.isSome_iff_exists, List.lookup_isSome_iff]
  rw [accounts, List.map_map, List.mem_map]
  simp only [beq_iff_eq, Function.comp_apply]
  simp only [eq_comm]

theorem recovered {hdr initial h m i s} (ok : start? hdr initial = some (h,m))
    (row : List.lookup i m = some s) :
    i < 16 ∧ view m i = s ∧ bank h.accounts i = s.account := by
  have mem := (present ok i).mp ⟨s, row⟩
  have v : view m i = s := by simp [view, row]
  refine ⟨List.mem_range.mp (List.mem_filter.mp mem).1, v, ?_⟩
  rw [← (start_iff.mp ok).2.2.2, bank_view, v]

#print axioms present
#print axioms recovered

end FormLang.Architecture.ServiceResident.Grant.Restart
