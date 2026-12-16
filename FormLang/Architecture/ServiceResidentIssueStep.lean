import FormLang.Architecture.ServiceResidentIssueSequence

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
open Controller (Live complete)

/-- Prefix the remaining sweep with the settled reply and its actual service bill. -/
theorem cons {ram f nonce n s x e es u m c t y w b j cs last endN final z xs a k origin}
    (l : Live ram nonce n s ((e::es).map Entry.frame) x)
    (cnt : counter x ≤ n) (pick : Scheduler.Pick x u m c) (eq : c.owner = e.frame.owner)
    (hit : ∃ q r, Sys.KReady.X64.Native (Scheduler.enter .probe x) r q c.cost (22+16*c.probes) ∧
      r.m.mem (r.r RSP) = 0x11e550 ∧ Gate.Accepted (exec1 .ret r) u e.frame.owner)
    (o : At ram f nonce u e) (d : Settled ram f nonce n s t (es.map Entry.frame) u e y w b j)
    (tail : Swept ram f nonce origin (complete b e.frame.owner) cs last es endN final z xs a k) :
    Swept ram f nonce origin x (c::cs) last (e::es) endN final z (u::xs)
      (23+16*c.probes+elapsed u e+a) (j+k) := by
  have pub : Controller.published b e = Traffic.send (e.bytes nonce) ++ Traffic.receive (e.ack nonce) := by
    simp only [Controller.published,Controller.publish,d.output.reply,d.output.ticket]
  have h := Sweep.hit (l.mapped .probe) pick eq hit o d tail.steps
  rw [pub] at h
  have meter := (d.measure (by rw [pick.frame.count]; exact cnt)).pre pick.frame.count
  refine ⟨?_,tail.live,tail.table,tail.kept,meter.append tail.billed,tail.count⟩
  simpa only [Controller.receipts,Traffic.exchange,List.flatMap_cons,List.append_assoc] using h

#print axioms cons

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
