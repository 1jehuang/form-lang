import FormLang.Architecture.ServiceResidentRosterDefs

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)

theorem apply_iff {b : Boot} {a z : Directory} :
    b.apply? a = some z ↔ ∃ h m n u, Checked b a z h m n u := by
  constructor
  · intro ok
    unfold Boot.apply? at ok
    cases hs : start? b.header b.initial with
    | none => simp [hs] at ok
    | some pair =>
      obtain ⟨h,m⟩ := pair
      simp only [hs, bind, Option.bind] at ok
      split at ok
      · rename_i gate
        cases hc : check h h.start m b.turns with
        | none => simp [hc] at ok
        | some pair =>
          obtain ⟨u,n⟩ := pair
          simp [hc] at ok
          refine ⟨h,m,n,u,hs,gate.1,gate.2.1,?_,check_iff.mp hc,ok.symm⟩
          intro i p mem
          have hit := List.all_eq_true.mp gate.2.2 (i,p) mem
          cases ha : a p <;> cases hm : m.lookup i <;>
            simp [backed, ha, hm, same_iff] at hit ⊢
          exact hit
      · contradiction
  · rintro ⟨h,m,n,u,c⟩
    have all : b.seats.all (backed a m) = true := by
      apply List.all_eq_true.mpr
      rintro ⟨i,p⟩ mem
      obtain ⟨x,ha,hm⟩ := c.present i p mem
      simp [backed, ha, hm, same_iff]
    simp [Boot.apply?, c.start, c.slots, c.distinct, all, check_iff.mpr c.paid, c.result]

#print axioms apply_iff
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
