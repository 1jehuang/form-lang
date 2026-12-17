import FormLang.Architecture.ServiceResidentCustodyBooked
import FormLang.Architecture.ServiceResidentCustodyAbandoned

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

/-- Booted costs and debts incurred without running the guest add up to
exactly the checked endpoint. In particular a settled abandonment is not
lost merely because its record carried an issue flag. -/
theorem realize {p a ps z xs} (r : Grant.Restart.Recorded p a ps z xs) :
    ∃ es, Supplied ps es ∧
      a.account.epoch + es.length + (abandoned p a ps).length = z.account.epoch ∧
      (es.map Entry.charge).sum + ((abandoned p a ps).map (fun j => Sys.KServiceRecovery.price j.q)).sum +
        z.account.fuel = a.account.fuel := by
  induction r with
  | nil => exact ⟨[],.nil,rfl,Nat.zero_add _⟩
  | @boot a u z ps xs ys b book _ ih =>
    obtain ⟨tape,cast,run,count,cost⟩ := booked book
    obtain ⟨h,m,w,n,_,_,start,here,approved,result,_⟩ := book
    have paid : b.run a = some u := Visit.run_iff.mpr ⟨h,m,w,n,start,here,approved,result⟩
    obtain ⟨es,rest,steps,fuel⟩ := ih
    refine ⟨_,.boot cast run rest,?_⟩
    simp only [abandoned,paid,Option.getD_some,List.length_append,List.map_append,List.sum_append]
    constructor <;> omega
  | @gap a u z ps xs g ok _ ih =>
    obtain ⟨eq,count,cost⟩ := gap ok
    obtain ⟨es,rest,steps,fuel⟩ := ih
    refine ⟨es,.gap g rest,?_⟩
    simp only [abandoned,← eq,List.length_append,List.map_append,List.sum_append]
    constructor <;> omega

#print axioms realize

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
