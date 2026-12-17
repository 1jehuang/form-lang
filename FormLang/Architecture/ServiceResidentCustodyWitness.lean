import FormLang.Architecture.ServiceResidentRejoin
import FormLang.Architecture.ServiceResidentRestart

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
/-- One projected service run, retaining its own startup inputs, serial
streams, boot pulses, guest controller, and terminal or parked state. -/
structure Capture where
  ram : BootByteWalk.Bytes
  cpu : XSt
  plan : ServicePilotProbeBoot.Plan
  origin : XSt
  ie : Bool
  st : Status
  data : Status
  irq : Mask.Supply
  pulses : List Pulse
  replies : List Hardware.ServiceDma.Reply
  v : Enroll.S
  header : Header
  batch : Batch
  s : Enroll.S
  k : Nat
  y : Enroll.S
  f : Controller.Inputs
  rows : List Row
  last : End
  legs : List Leg
  dst : Result

def Capture.log (c : Capture) := Bootstrap.log c.rows c.legs

/-- Compare the common part of the consumed input and the forecast, not
an ACK, successful exit, durable record, or client identity. -/
structure Live (b : Visit) (c : Capture) : Prop where
  startup : Startup.Run c.ram c.cpu c.plan c.origin
  active : Relay.execute c.origin c.ie c.st c.data c.irq c.pulses = some (.active c.v,c.replies)
  path : Bootstrap.Run c.ram c.origin c.ie c.st c.data c.irq c.pulses c.v c.header c.batch c.s c.k
    c.y c.f c.rows c.last c.legs c.dst
  matchInput : ∃ t, Stream.predict? b.header (b.turns.map Exchange.data) [0,0] = some t ∧
    Conform.overlap c.data 0 (Conform.rx c.dst) t.input = true

/-- Select the principal's publications *after* taking each boot-local
prefix. A gap records a lost reservation, not a fabricated execution. -/
inductive Observed : List Part → List Entry → Prop where
  | nil : Observed [] []
  | gap {ps es} (g : Lost) (rest : Observed ps es) : Observed (.gap g :: ps) es
  | empty {ps es} (b : Visit) (stop : b.turns = []) (rest : Observed ps es) :
      Observed (.boot b :: ps) es
  | boot {b c ps es} (r : Live b c) (k : Nat) (rest : Observed ps es) :
      Observed (.boot b :: ps) (owned b.slot (c.log.take k) ++ es)

#print axioms Capture.log
#print axioms Live
#print axioms Observed

end FormLang.Architecture.ServiceResidentWitnessElf.Custody
