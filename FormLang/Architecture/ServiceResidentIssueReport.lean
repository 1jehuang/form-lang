import FormLang.Architecture.ServiceResidentIssueComplete
import FormLang.Architecture.ServiceResidentIssueSum
import FormLang.Architecture.ServiceResidentIssueServiceBill
import FormLang.Architecture.ServiceResidentIssueRetire

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KResident.Review (Book view)
open Sys.KReady.Progress (Agreement)
open ServicePilotWirePoll (Status)
open ServiceResident (Shutdown returnState)
open ServiceResidentCalls (work)

/-- One witness for the actual ordered admissions, charges and exit states.
These two instruction counts exclude the wire and machine cleanup clocks. -/
structure Report (ram : Bytes) (origin : XSt) (f : Controller.Inputs) (h : Header)
    (b : Batch) (bs : List Batch) (t : Stream.Trace) (u : State) (n : Book) (st : Status)
    (j : Nat) (x z : XSt) (rs : List Round) (xs : List XSt) (a k : Nat) : Prop where
  path : Completion ram f h origin x b bs t.entries u z rs xs a k
  order : Agreement (b::bs) t.entries u rs (Sys.Kernel.rec u.cursor)
  invoked : counter z = (t.entries.filterMap work).length
  numbered : z.m.mem 0x11b400 = t.entries.length
  owners : (rs.flatMap Round.hits).map Call.owner = t.entries.map (fun e => e.frame.owner)
  control : a = Gate.price rs + Packet.bill t.entries + bill t.entries xs ∧
    352*(b::bs).length ≤ a ∧ a ≤ 2935*(b::bs).length
  service : k = ((t.entries.filterMap work).map ServiceResident.price).sum ∧
    4163*counter z ≤ k ∧ k ≤ 4164*counter z + 50*(t.entries.map Entry.charge).sum ∧
    k ≤ 16960*counter z
  done : Shutdown origin z (Traffic.schedule h (b::bs)) st j
  rows : ∀ i, i < 16 → account bankLayout (Return.afterRet (returnState z (st (j-1)))) i =
    (view n i).account
  terminal : ServiceResidentBus.Certified (Return.afterRet (returnState z (st (j-1)))) 0x1003da true 20524

theorem report {ram h origin b bs u st j m offers n} {t : Stream.Trace}
    (verified : ServiceResident.Grant.Verified h m offers u n (b::bs) t)
    (walk : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs)))
    {d s l y v} (loaded : Submit.Loaded ram origin h b st d s l y v)
    (keep : Kept origin (Enroll.machine y)) (f : Controller.Inputs) :
    ∃ z rs xs a k, Report ram origin f h b bs t u n st j (Enroll.machine y) z rs xs a k := by
  obtain ⟨z,rs,xs,a,k,path⟩ := complete verified.run loaded.rows loaded.active loaded.zero f keep
  obtain ⟨_,owners,price⟩ := path.price
  obtain ⟨_,shut,cert⟩ := path.closed verified.run walk
  have count := path.measure.count
  rw [loaded.zero,Nat.zero_add] at count
  refine ⟨z,rs,xs,a,k,path,Sys.KReady.Progress.session_matches verified.run path.rounds,
    count,path.live.seq.trans verified.run.numbers.1,owners,price,path.priced loaded.zero,
    shut,?_,cert⟩
  intro i hi
  exact (path.live.held i hi).trans (verified.balance i).symm

#print axioms Report
#print axioms report

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
