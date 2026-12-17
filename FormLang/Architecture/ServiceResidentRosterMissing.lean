import FormLang.Architecture.ServiceResidentRosterJoint

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Roster
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot)
open ServiceResidentWitnessElf

private theorem recoverRow {a d e row cut} (ok : step a e = some d)
    (f : Full e row) (o : Cut e cut) : cut ++ row.drop cut.length = row := by
  cases o with
  | gap | stop => simp
  | @live b c r k =>
    cases f with
    | boot forecast _ =>
      obtain ⟨_,_,_,_,ch⟩ := apply_iff.mp (show b.apply? a = some d from ok)
      obtain ⟨bs,t,v⟩ := Grant.verify ch.start ch.paid
      rw [(start_iff.mp ch.start).2.1,v.forecast] at forecast
      cases forecast
      obtain ⟨_,pred,test⟩ := r.matchInput
      simp only [Boot.visit,(start_iff.mp ch.start).2.1,v.forecast,Option.some.injEq] at pred
      cases pred
      obtain ⟨_,receipt⟩ := Conform.receipt r.path v test
      obtain ⟨later,eq⟩ := receipt.issued.issued
      rw [eq]
      generalize h : c.log.take k = xs
      have split := List.take_append_drop k c.log
      rw [h] at split
      unfold Custody.Capture.log at split
      rw [← split,List.append_assoc,List.drop_left]

private theorem recover {a z log rows cuts} (ok : run a log = some z)
    (f : Shared Full log rows) (o : Shared Cut log cuts) :
    cuts.zipWith List.append (missed rows cuts) = rows ∧ cuts.length = rows.length ∧
    ∀ cost : Entry → Nat, (cuts.flatten.map cost).sum +
      ((missed rows cuts).flatten.map cost).sum = (rows.flatten.map cost).sum := by
  induction f generalizing a cuts with
  | nil => cases o; simp [missed]
  | @cons e row log rows one rest ih =>
    cases o with
    | cons cut tail =>
      cases hs : step a e with
      | none => simp [run,List.foldlM_cons,hs] at ok
      | some d =>
        obtain ⟨zip,len,total⟩ := ih (a := d) (by simpa [run,List.foldlM_cons,hs] using ok) tail
        have head := recoverRow hs one cut
        refine ⟨?_,by simp [len],?_⟩
        · simp only [missed,List.zipWith_cons_cons] at zip ⊢
          rw [zip]
          exact congrArg (fun x => x :: rows) head
        intro cost
        have bill := congrArg (fun xs => (xs.map cost).sum) head
        specialize total cost
        simp only [missed,List.zipWith_cons_cons,List.flatten_cons,List.map_append,List.sum_append] at bill total ⊢
        omega

theorem Joint.missing {a z log rows cuts} (c : Joint a z log rows) (o : Shared Cut log cuts) :
    cuts.zipWith List.append (missed rows cuts) = rows ∧ cuts.length = rows.length ∧
    ∀ cost : Entry → Nat, (cuts.flatten.map cost).sum +
      ((missed rows cuts).flatten.map cost).sum = (rows.flatten.map cost).sum :=
  recover c.checked c.full o

#print axioms recoverRow
#print axioms recover
#print axioms Joint.missing
end FormLang.Architecture.ServiceResident.Grant.Restart.Roster
