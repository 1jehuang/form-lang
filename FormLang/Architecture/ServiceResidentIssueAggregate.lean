import FormLang.Architecture.ServiceResidentIssuePrice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)

/-- Scheduler, guards, parser and account instructions in the fixed 64-bit resident
projection only. This does not establish timing or C reachability. -/
theorem aggregate {P : XSt → Entry → Prop} {ram f h y b bs es u z k xs}
    (g : Gate.Across ram f h y b bs es u z k) (p : Packet.Each P es xs) :
    ∃ rs, Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) rs (Sys.Kernel.rec u.cursor) ∧
      (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner) ∧
      352*(b::bs).length ≤ Gate.price rs + Packet.bill es + bill es xs ∧
      Gate.price rs + Packet.bill es + bill es xs ≤ 2935*(b::bs).length := by
  obtain ⟨rs, tr, owners, lo, hi⟩ := Packet.aggregate g
  refine ⟨rs, tr, owners, ?_⟩
  have count := congrArg List.length owners
  have rep := tr.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  simp only [List.length_map] at count service scans
  have charges := Issue.bounds p
  omega

#print axioms aggregate

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
