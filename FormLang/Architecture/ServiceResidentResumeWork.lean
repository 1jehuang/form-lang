import FormLang.Architecture.ServiceResidentResumeClock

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
/-- Live witnesses for *one* slot. The entry clock charges neither the
following slots of the logical replay nor another request with this owner. -/
structure Report where
  before : Bank
  after : Bank
  pending : List Frame
  guard : XSt
  parsed : XSt
  charged : XSt
  target : Gate.S
  result : XSt
  service : Nat
  pub : XSt

structure Work (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (nonce count : Nat)
    (x : XSt) (e : Entry) (a : Report) : Prop where
  settled : Issue.Settled ram f nonce count a.before a.after a.pending x e a.parsed a.charged a.result a.service
  transfer : Transfer.Receipt ram (f count) x e a.guard a.parsed a.charged a.result a.service a.target
  guest : ∀ q, Issue.choice x e = .run q →
    Reclaim.Reclaimed ram (f count) e q a.charged a.target.cpu a.result a.service
  publish : Answer.Publication a.result e a.pub
  safe : Answer.Isolated ram nonce a.after a.pending a.result e
  source : Transmit.Source ram f nonce x e a.pub a.after a.pending

/-- No existential re-selection on the far side of the decision. The actual
paid or skipped CPU, timer, live account range and serial are retained. -/
structure Served (ram : BootByteWalk.Bytes) (origin : XSt) (f : Controller.Inputs)
    (h : Header) (bank : Bank) (count : Nat) (v : S) (o : Repeat.Visit) (a : Report) : Prop where
  work : Work ram f h.nonce count o.sel o.entry a
  front : o.slots.head? = some o.sel
  room : count < 2^64-1
  credit : Repeat.Within o.sel o.entry
  number : o.entry.number = count+1
  banked : ∀ q, q < 16 → a.before q = bank q
  price : o.ticks = Repeat.toll o.sel o.entry
  edge : o.finish = .issue (Repeat.channels v) ⟨Issue.target (Issue.choice o.sel o.entry),a.charged⟩
  anchor : Refusal.Armed origin o.sel
  mask : o.sel.r 15 = h.enabled

end FormLang.Architecture.ServiceResidentWitnessElf.Resume
