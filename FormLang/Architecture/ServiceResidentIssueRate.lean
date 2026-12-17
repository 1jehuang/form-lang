import FormLang.Architecture.ServiceResidentIssueAggregate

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

/-- Controller instruction bounds for the matched rounds in the fixed 64-bit
resident projection. No hardware timing or C reachability claim is made. -/
theorem rate {ms rs stop es xs} {P : XSt → Entry → Prop}
    (tr : Rounds (Sys.Kernel.rec 15) ms rs stop)
    (order : (rs.flatMap Round.hits).map Call.owner = es.map (fun e => e.frame.owner))
    (p : Packet.Each P es xs) :
    352*ms.length ≤ Gate.price rs + Packet.bill es + bill es xs ∧
    Gate.price rs + Packet.bill es + bill es xs ≤ 2935*ms.length := by
  have count := congrArg List.length order
  simp only [List.length_map] at count
  have rep := tr.report (by decide)
  have service := rep.service
  have hits := rep.hits
  have scans := rep.scans
  have gate := Gate.bounds tr
  have packet := Packet.bounds es
  have charges := Issue.bounds p
  omega

#print axioms rate

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
