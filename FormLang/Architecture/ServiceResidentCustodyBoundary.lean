import FormLang.Architecture.ServiceResidentCustodyCut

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

theorem Observed.splice {xs ys es} (obs : Observed (xs ++ ys) es) :
    ∃ left right, es = left ++ right ∧ Observed xs left ∧ Observed ys right := by
  induction xs generalizing es with
  | nil => exact ⟨[], es, rfl, .nil, obs⟩
  | cons x xs ih =>
    rw [List.cons_append] at obs
    cases obs with
    | gap g rest =>
      obtain ⟨l,r,eq,left,right⟩ := ih rest
      exact ⟨l,r,eq,.gap g left,right⟩
    | empty b stop rest =>
      obtain ⟨l,r,eq,left,right⟩ := ih rest
      exact ⟨l,r,eq,.empty b stop left,right⟩
    | boot live k rest =>
      obtain ⟨l,r,eq,left,right⟩ := ih rest
      exact ⟨_,r,by rw [eq, List.append_assoc],.boot live k left,right⟩

theorem Observed.rollback {p a ps z es} (o : Observed ps es) (ok : replay p a ps = some z)
    (used : es ≠ []) {b : Visit} {h m} (start : start? b.header b.initial = some (h,m))
    (old : m.lookup b.slot = some a) (tail : List Part) : replay p a (ps ++ .boot b :: tail) = none :=
  Grant.Restart.rollback ok (o.charged ok) used start old tail

#print axioms Observed.splice
#print axioms Observed.rollback

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
