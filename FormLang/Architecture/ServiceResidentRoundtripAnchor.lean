import FormLang.Architecture.ServiceResidentRoundtripSourceTimer
import FormLang.Architecture.ServiceResidentRoundtripSourceImage

namespace FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
open Circulate (Boundary Credit BatchRun Row End invoice)
open ServiceResidentWipe
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {st d l ops x e a pub bank fs t n z} {c : Call} {y : XSt}
variable {u w : Status} {irq : Mask.Supply} {k : Nat}

/-- Start a session directly at the selector miss of the indexed row.
The actual exchange can differ from the scheduled one, including its
ACK CPU and status count. No intervening refill is required. -/
theorem port (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z)
    (obj : Reclaim.Object x.m.mem) (lit : Renew.Literal x.m.mem)
    (allow : Permit.Has h.enabled x e) (small : Repeat.Within x e)
    {price last} (link : r.visit.Linked price last)
    (q : Advance.Passage origin x e c [] last y) :
    Ready ram origin h ⟨e.frame.owner,e.number,bank,y,Circulate.after last⟩ := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,p⟩ := link
  obtain ⟨_,_,_,table,live,_⟩ := q.drained p
  have writer := Notify.start p r.mark r.off q
  have clean : Controller.CleanStage y := (q.clean p q.route.path).1.stage
  obtain ⟨image,words⟩ := source_image p q obj
  have enable := (Permit.passage q).trans ((Permit.receipt p).trans (Permit.source p.sent.origin))
  exact ⟨⟨live,q.armed,clean,words,enable.trans allow,q.ports,image,Renew.magic p lit q,
    writer.data.1,writer.idle,(source_timer p q small).2,Repeat.fit r⟩,
    table,r.visit.ticket.owner,writer⟩

#print axioms port

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
