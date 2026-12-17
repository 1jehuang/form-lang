import FormLang.Architecture.ServiceResidentResumeServe
import FormLang.Architecture.ServiceResidentResumeCarry
import FormLang.Architecture.ServiceResidentResumeFlight
import FormLang.Architecture.ServiceResidentResumeTimer
import FormLang.Architecture.ServiceResidentResumePool

namespace FormLang.Architecture.ServiceResidentWitnessElf.Resume
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
/-- Start the next wire exchange only from a reached answer publication.
On the paid path this is the endpoint of the post-guest segment. -/
def wire (origin : XSt) (ie : Bool) (u w : Status) (irq : Mask.Supply) (k : Nat) : Phase → Option Refusal.State
  | .answer io s => if s.pc = 0x11e848 then
      Refusal.run origin ie u w irq k (Refusal.start s.cpu io.reads io.rx io.sent) else none
  | _ => none

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f st d l ops x e a pub fs t n z} {c : Call} {irq : Mask.Supply}
variable {r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z}
variable {o : Repeat.Visit}
variable {rep : Report} {ie : Bool} {billIO : Nat} {last : Refusal.State}

/-- A live retry from one round's final publication, including exactly
one further response attempt. No hypothesis about the later status tape,
ACK contents, guest selection or spare capacity in the remaining batch. -/
structure Delivery (r : Notify.Row ram origin f h.nonce st d l ops x e c [] a pub bank fs t n z) (u w : Status)
    (irq : Mask.Supply) (m : Nat) (v : S) (o : Repeat.Visit) (rep : Report)
    (billIO : Nat) (last : Refusal.State) : Prop where
  handoff : Repeat.Handoff (h := h) r u w irq m v o
  served : Served ram origin f h bank e.number v o rep
  object : Reclaim.Object rep.pub.m.mem
  literal : Renew.Literal rep.pub.m.mem
  marker : Notify.Marker rep.pub.m.mem
  off : rep.pub.m.mem 0x109000 = 0
  exchange : Refusal.Exchange origin rep.pub u w v.reads v.rx v.sent billIO last

theorem deliver (p : Repeat.Handoff (h := h) r u w irq m v o) (obj : Reclaim.Object x.m.mem)
    (lit : Renew.Literal x.m.mem) (room : e.number < 2^64-1) :
    ∃ rep billIO last, Delivery (h := h) r u w irq m v o rep billIO last := by
  obtain ⟨rep,s⟩ := serve p obj room
  obtain ⟨l,mk,off⟩ := retained p lit
  obtain ⟨c,l',mk',off'⟩ := s.work.keep (reset p obj) l mk off
  obtain ⟨k,p',attempt⟩ := Refusal.exchange s.anchor.toAnchor s.work.source u w v.reads v.rx v.sent
  exact ⟨rep,k,p',p,s,c,l',mk',off',attempt⟩

theorem Delivery.fly (dly : Delivery (h := h) r u w irq m v o rep billIO last) (ie : Bool) :
    Flight ram origin ie u w irq (f e.number) o.sel o.entry rep (Repeat.channels v)
      (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) (m+o.span) := by
  apply dly.served.work.fly
  have path := prior ((Repeat.Cycle.next dly.handoff).execute ie).1
  rw [dly.served.edge] at path
  exact path

theorem Delivery.execute (dly : Delivery (h := h) r u w irq m v o rep billIO last) (ie : Bool) :
    Flight ram origin ie u w irq (f e.number) o.sel o.entry rep (Repeat.channels v)
      (latch (Repeat.latch (Refill.latch (Notify.beginAt pub a.first (Echo.cursor a) a.out)))) (m+o.span) ∧
    wire origin ie u w irq billIO (stop (Repeat.channels v) rep) = some last ∧ Refusal.Terminal last :=
  ⟨dly.fly ie, dly.exchange.execute ie irq⟩

#print axioms wire
#print axioms deliver
#print axioms Delivery.fly
#print axioms Delivery.execute

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
