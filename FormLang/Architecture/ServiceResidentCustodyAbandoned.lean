import FormLang.Architecture.ServiceResidentCustodySupply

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

/-- Settlement may mark a debit issued even without a guest visit. -/
theorem gap {p a b} {g : Lost} (ok : g.run p a = some b) :
    b = g.db ∧ a.account.epoch + (Grant.Restart.paid (g.action p a)).toList.length = b.account.epoch ∧
      ((Grant.Restart.paid (g.action p a)).toList.map (fun j => Sys.KServiceRecovery.price j.q)).sum + b.account.fuel = a.account.fuel := by
  have tr : Rate.Trace p a [g.action p a] b := .cons (Lost.step ok) (.nil b)
  have one : [g.action p a].filterMap Grant.Restart.paid =
      (Grant.Restart.paid (g.action p a)).toList := by
    cases g.action p a <;> rfl
  have len := congrArg List.length (Grant.Restart.tickets tr)
  rw [one, List.length_map, List.length_range'] at len
  refine ⟨((g.allowed p a b).mp ok).1, ?_, ?_⟩
  · rw [len, tr.meter.2.1]
  · rw [← one]
    exact Grant.Restart.balance tr

theorem lost {p a ps z xs} (r : Grant.Restart.Recorded p a ps z xs) :
    (abandoned p a ps).Sublist (xs.filterMap Grant.Restart.paid) := by
  induction r with
  | nil => exact .slnil
  | @boot a b z ps xs ys v booked _ ih =>
    obtain ⟨h,m,u,n,_,_,start,here,approved,endpt,_⟩ := booked
    have run : v.run a = some b := Visit.run_iff.mpr ⟨h,m,u,n,start,here,approved,endpt⟩
    rw [abandoned, run, Option.getD_some, List.filterMap_append]
    exact ih.trans (List.sublist_append_right _ _)
  | @gap a b z ps ys g ok _ ih =>
    rw [abandoned, ← (gap ok).1]
    cases g.action p a with
    | reject | reopen => exact ih
    | paid j _ _ => exact .cons_cons j ih

#print axioms gap
#print axioms lost

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
