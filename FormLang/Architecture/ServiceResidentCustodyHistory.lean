import FormLang.Architecture.ServiceResidentCustodySupply
import FormLang.Architecture.ServiceResidentCustodyReview

namespace FormLang.Architecture.ServiceResidentWitnessElf.Custody
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident
open Sys.KResident.Review (Book Exchange Approved start? start_iff view)
open Sys.KResident.Rate (Snapshot Record)
open Sys.KServiceRecovery (Job)
open ServiceResident
open ServiceResident.Grant (Verified offered)
open ServiceResident.Grant.Restart (Part Visit Lost Linked Audit replay Charged)
open ServiceResidentBus (Pulse ticks)
open Circulate (Row End)
open Roundtrip (Leg Result)

theorem Supplied.unique {ps es fs} (s : Supplied ps es) (t : Supplied ps fs) : es = fs := by
  induction s generalizing fs with
  | nil => cases t; rfl
  | gap g _ ih => cases t with | gap _ rest => exact ih rest
  | boot cast _ _ ih =>
    cases t with
    | boot other _ rest =>
      cases Option.some.inj (cast.symm.trans other)
      rw [ih rest]

theorem Supplied.includes {ps es fs} (s : Supplied ps es) (t : Observed ps fs)
    {p a z} (ok : replay p a ps = some z) : fs.Sublist es := by
  induction s generalizing fs a with
  | nil => cases t; exact List.Sublist.refl _
  | @gap ps es g _ ih =>
    obtain ⟨_,_,tail⟩ := (Grant.Restart.split (xs := [.gap g]) (ys := ps)).mp ok
    cases t with | gap _ rest => exact ih rest tail
  | @boot b tape ps es cast _ _ ih =>
    obtain ⟨u,head,tail⟩ := (Grant.Restart.split (xs := [.boot b]) (ys := ps)).mp ok
    cases t with
    | empty _ _ rest => exact (ih rest tail).trans (List.sublist_append_right _ _)
    | @boot _ c _ _ r k rest =>
      simp only [replay, List.foldlM_cons, List.foldlM_nil, Grant.Restart.advance,
        Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
        exists_eq_right] at head
      obtain ⟨_,_,_,_,_,start,_,_,_,receipt⟩ := r.review head
      rw [(start_iff.mp start).2.1,receipt.verified.forecast] at cast
      cases cast
      obtain ⟨later,eq⟩ := receipt.issued.issued
      rw [eq]
      apply List.Sublist.append _ (ih rest tail)
      exact ((List.take_sublist k c.log).trans (List.sublist_append_left _ later)).filter _

#print axioms Supplied.unique
#print axioms Supplied.includes

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
