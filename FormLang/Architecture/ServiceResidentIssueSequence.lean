import FormLang.Architecture.ServiceResidentIssueSettle
import FormLang.Architecture.ServiceResidentIssueCost
import FormLang.Architecture.ServiceResidentIssueDebit
import FormLang.Architecture.ServiceResidentIssuePhases
import FormLang.Architecture.ServiceResidentIssueCut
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

/-- State needed again at the *next* selection, including the saved words
and cleanup windows. No reinstallation between guest calls. -/
structure Kept (origin x : XSt) : Prop where
  code : Code x.m.mem
  fits : Words x
  saved : Prologue.Saved origin x
  stage : Controller.CleanStage x
  text : ServiceResidentWipe.Scrub.Text (bytes x)

/-- The two counters are disjoint: selector with RET, guard, parser and
account instructions, then stage, user and reset. Chronological operations
record the logical publication and ACK, not an instruction model of UART. -/
inductive Sweep (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (last : Call) :
    XSt → List Call → List Entry → XSt → List XSt → List Traffic.Op → Nat → Nat → Prop where
  | idle {x y m} : Scheduler.Mapped (Scheduler.spill .idle x) → Scheduler.Miss x y m last →
      Sweep ram f nonce last x [] [] y [] (Traffic.send (Publish.nextBytes y)) (23+16*last.probes) 0
  | hit {x u v w b z m c cs e es n s t xs ops a j k} :
      Scheduler.Mapped (Scheduler.spill .probe x) → Scheduler.Pick x u m c → c.owner = e.frame.owner →
      (∃ q r, Sys.KReady.X64.Native (Scheduler.enter .probe x) r q c.cost (22+16*c.probes) ∧
        r.m.mem (r.r RSP) = 0x11e550 ∧ Gate.Accepted (exec1 .ret r) u e.frame.owner) →
      At ram f nonce u e → Settled ram f nonce n s t (es.map Entry.frame) u e v w b j →
      Sweep ram f nonce last (Controller.complete b e.frame.owner) cs es z xs ops a k →
      Sweep ram f nonce last x (c::cs) (e::es) z (u::xs) (Controller.published b e ++ ops)
        (23+16*c.probes+elapsed u e+a) (j+k)

structure Swept (ram : Bytes) (f : Controller.Inputs) (nonce : Nat) (origin x : XSt)
    (cs : List Call) (last : Call) (es : List Entry) (endN : Nat) (t : Bank)
    (z : XSt) (xs : List XSt) (a k : Nat) : Prop where
  steps : Sweep ram f nonce last x cs es z xs (Controller.receipts nonce endN es) a k
  live : Controller.Live ram nonce endN t [] z
  table : Scheduler.Table z (last.output.mem Sys.Kernel.CUR) 0
  kept : Kept origin z
  billed : Controller.Measured x es z k
  count : counter z ≤ endN

#print axioms Sweep
#print axioms Swept

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
