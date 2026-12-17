import FormLang.Architecture.ServiceResidentResume

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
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
/-- Live state shared by the first CALL, each accepted ACK and the next
selected CPU. A schedule certifies which bit the ring should find, not a
fresh CPU or a future response. The ledger ranges over the 16 live rows. -/
structure Boundary (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (n : Nat) (s : Bank) (es : List Entry) (x : XSt) : Prop where
  live : Controller.Live ram h.nonce n s (es.map Entry.frame) x
  armed : Refusal.Armed origin x
  clean : Controller.CleanStage x
  words : Issue.Words x
  enabled : x.r 15 = h.enabled
  ports : Transmit.Ports x
  object : Reclaim.Object x.m.mem
  literal : Renew.Literal x.m.mem
  marker : Notify.Marker x.m.mem
  inactive : x.m.mem 0x109000 = 0
  metered : counter x ≤ n
  fit : n < 2^64

/-- The initial CALL is already charged by intake. At an ACK the caller
must issue all three setup instructions again. -/
def start (first : Bool) (x : XSt) : Advance.State :=
  if first then .native 0 (Scheduler.enter .probe x)
  else .caller ⟨if x.r 13 = 0 then 0x11eb05 else 0x11e541,x⟩

def cost (first : Bool) (c : Call) := (if first then 40 else 43) + 16*c.probes

structure Selection (first : Bool) (x y : XSt) (c : Call) : Prop where
  pick : Scheduler.Pick x y (x.r 13) c
  hit : ∃ g, Gate.Accepted g y c.owner
  route : Advance.Route (cost first c) (start first x) (.gate (Packet.entry y))
  probes : 1 ≤ c.probes ∧ c.probes ≤ 16

/-- Absolute status cursor, data cursor and all prior output, unchanged
through the next selector. -/
def after (z : Echo.S) : Channels := ⟨z.reads,z.rx,z.sent⟩

theorem ack_start {ram f nonce count x e a} (p : Work ram f nonce count x e a) {origin u w i r out k z}
    (ack : Refusal.Exchange origin a.pub u w i r out k (.ack z)) (small : x.r 13 < 2^16) :
    start false (Echo.machine z) = Advance.start z := by
  obtain ⟨mask,pc,_⟩ := p.endpoint ack small
  change Advance.State.caller ⟨if z.mask = 0 then _ else _,_⟩ = _
  rw [mask,Advance.start,pc]

#print axioms Boundary
#print axioms Selection
#print axioms ack_start

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
