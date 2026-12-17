import FormLang.Architecture.ServiceResidentCustodyActive
import FormLang.Architecture.ServiceResidentCustodyRead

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

theorem Live.service {b c a z i row} (r : Live b c) (ok : b.run a = some z)
    (hit : (Fence.published c.rows c.legs)[i]? = some row) :
    ∃ m n bs job, start? b.header b.initial = some (c.header,m) ∧ m.lookup b.slot = some a ∧
      z = view n b.slot ∧ Conform.Authorized c.ram c.origin c.header c.f c.st c.data m n bs c.log i row.entry row job ∧
      ((job.q.cancel = true ∧ ServiceResidentCalls.work row.entry = none ∧ row.entry.response = .cancelled) ∨
       (job.q.cancel = false ∧ ServiceResidentCalls.work row.entry = some job.q ∧
          Rejoin.Execution c.ram c.origin c.header c.f c.st c.data c.pulses c.replies i row job.q)) := by
  obtain ⟨m,_,n,bs,_,start,found,_,result,receipt⟩ := r.review ok
  obtain ⟨job,auth⟩ := Expiration.reviewed r.path hit receipt
  refine ⟨m,n,bs,job,start,found,result,auth,?_⟩
  cases cancel : job.q.cancel with
  | true => exact .inl ⟨rfl,(Expiration.skip auth cancel).1,(auth.cancelled cancel).2⟩
  | false =>
    obtain ⟨_,att⟩ := auth.observed.attempt
    have work := (Interrupt.paid att.job job.q).mpr (auth.ran cancel).1
    exact .inr ⟨rfl,work,r.work hit work⟩

#print axioms Live.service

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
