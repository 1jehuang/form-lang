import FormLang.Architecture.ServiceResidentCustodyWitness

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

/-- Review a checked visit against the fixed 64-bit resident projection. -/
theorem Live.review {b c a z} (r : Live b c) (ok : b.run a = some z) :
    ∃ m w n bs tape, start? b.header b.initial = some (c.header,m) ∧ m.lookup b.slot = some a ∧
      Approved c.header c.header.start m b.turns w n ∧ z = view n b.slot ∧
      Conform.Receipt c.header m b.turns w n bs tape c.data c.log c.dst := by
  obtain ⟨h,m,w,n,start,found,approved,result⟩ := Grant.Restart.Visit.run_iff.mp ok
  obtain ⟨bs,tape,v⟩ := Grant.verify start approved
  obtain ⟨t,forecast,test⟩ := r.matchInput
  rw [(start_iff.mp start).2.1,v.forecast] at forecast
  cases forecast
  obtain ⟨same,receipt⟩ := Conform.receipt r.path v test
  subst h
  exact ⟨m,w,n,bs,tape,start,found,approved,result,receipt⟩

#print axioms Live.review

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
