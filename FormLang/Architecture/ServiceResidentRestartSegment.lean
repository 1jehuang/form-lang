import FormLang.Architecture.ServiceResidentRestartIssued

namespace FormLang.Architecture.ServiceResident.Grant.Restart
open Sys.KResident Sys.KResident.Review
open Sys.KService (Account Request Response)
open Sys.KServiceSession (Frame)
open Sys.KServiceRecovery (Job price)
open Sys.KResident.Rate (Snapshot Record)

/-- The projected history replays for the same principal and endpoints. -/
theorem Recorded.replays {p a ps z xs} (h : Recorded p a ps z xs) :
    replay p a ps = some z ∧ Rate.Trace p a xs z := by
  induction h with
  | nil a => exact ⟨rfl, .nil a⟩
  | @boot a b z ps xs ys v paid _ ih =>
    obtain ⟨h,m,u,n,_,_,start,here,approved,last,_,tr,_⟩ := paid
    refine ⟨(split (xs := [.boot v]) (ys := ps)).mpr ⟨b,?_,ih.1⟩, concat tr ih.2⟩
    simp [replay, List.foldlM_cons, advance]
    exact Visit.run_iff.mpr ⟨h,m,u,n,start,here,approved,last⟩
  | @gap a b z ps ys g ok _ ih =>
    refine ⟨(split (xs := [.gap g]) (ys := ps)).mpr ⟨b,?_,ih.1⟩, .cons (Lost.step ok) ih.2⟩
    simpa [replay, List.foldlM_cons, advance] using ok

/-- Cut at a part boundary, keeping each boot's entire record list together. -/
theorem Recorded.cut {p a ps qs z xs} (h : Recorded p a (ps ++ qs) z xs) :
    ∃ b ys zs, xs = ys ++ zs ∧ Recorded p a ps b ys ∧ Recorded p b qs z zs := by
  induction ps generalizing a xs with
  | nil => exact ⟨a, [], xs, rfl, .nil a, h⟩
  | cons part ps ih =>
    cases h with
    | @boot _ _ _ _ log _ _ paid later =>
      obtain ⟨b,ys,zs,rfl,left,right⟩ := ih later
      exact ⟨b, log ++ ys, zs, (List.append_assoc ..).symm, .boot paid left, right⟩
    | gap ok later =>
      obtain ⟨b,ys,zs,rfl,left,right⟩ := ih later
      exact ⟨b, _ :: ys, zs, rfl, .gap ok left, right⟩

#print axioms Recorded.replays
#print axioms Recorded.cut

end FormLang.Architecture.ServiceResident.Grant.Restart
