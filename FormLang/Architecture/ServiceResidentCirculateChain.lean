import FormLang.Architecture.ServiceResidentCirculateBoundary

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
/-- A row is recorded on publication, even if the receiver never ACKs it.
The selector's input, the selected CPU and the eventual wire state are
all independent of any hypothetical schedule after a failed response. -/
structure Row where
  first : Bool
  input : XSt
  io : Channels
  call : Call
  sel : XSt
  entry : Entry
  report : Report
  ticks : Nat
  last : Refusal.State

def Row.price (r : Row) := cost r.first r.call + Repeat.toll r.sel r.entry +
  Resume.bill r.entry + r.ticks

/-- Stop just before NEXT or at the actual scrubbed error OUT. The full
branch pays for one last selector but not a fictitious service or reply. -/
inductive End where
  | next (cursor : Nat) (cpu : XSt) (io : Channels)
  | full (first : Bool) (c : Call) (b : S)
  | refused (last : Refusal.State)

def End.extra : End → Nat
  | .next .. => 286
  | .full first c _ => cost first c + 20536
  | .refused _ => 0

def invoice (rows : List Row) (out : End) := (rows.map Row.price).sum + out.extra

structure Attempt (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (f : Controller.Inputs) (u w : Status) (n : Nat) (s : Bank) (es : List Entry)
    (r : Row) : Prop where
  before : Boundary ram origin h n s (r.entry::es) r.input
  scan : Selection r.first r.input r.sel r.call
  owner : r.call.owner = r.entry.frame.owner
  small : r.sel.r 13 < 2^16
  number : r.entry.number = n + 1
  fit : r.entry.number < 2^64
  job : Work ram f h.nonce n r.sel r.entry r.report
  source : r.report.before = s
  pending : r.report.pending = es.map Entry.frame
  exchange : Refusal.Exchange origin r.report.pub u w r.io.reads r.io.rx r.io.sent r.ticks r.last

/-- The only recursive constructor consumes a real ACK. In particular the
next selection starts at its returned CPU with exactly its three channel
values, its updated bank and the unserved frames. The same tape and guest
device family index every row. -/
inductive Chain (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header)
    (f : Controller.Inputs) (u w : Status) : Nat → Bank → List Entry → Bool →
    XSt → Channels → List Row → End → Prop where
  | done {n s x io i y c} :
      Boundary ram origin h n s [] x → i < 16 →
      Advance.Vacant x y (Sys.Kernel.rec i) (x.r 13) c →
      Chain ram origin h f u w n s [] false x io [] (.next i y io)
  | full {s e es first x io c y bad b} :
      Boundary ram origin h (2^64-1) s (e::es) x →
      Selection first x y c → c.owner = e.frame.owner →
      Repeat.Overflow ram origin h.nonce s e es y bad →
      Refusal.Recovery origin bad u w io.reads io.rx io.sent b →
      Chain ram origin h f u w (2^64-1) s (e::es) first x io [] (.full first c b)
  | refused {n s e es first x io c y a k last} :
      Attempt ram origin h f u w n s es ⟨first,x,io,c,y,e,a,k,last⟩ →
      Resume.Erased last →
      Chain ram origin h f u w n s (e::es) first x io [⟨first,x,io,c,y,e,a,k,last⟩] (.refused last)
  | more {n s e es first x io c y a k z rest out} :
      Attempt ram origin h f u w n s es ⟨first,x,io,c,y,e,a,k,.ack z⟩ →
      Chain ram origin h f u w (n+1) a.after es false (Echo.machine z) (after z) rest out →
      Chain ram origin h f u w n s (e::es) first x io (⟨first,x,io,c,y,e,a,k,.ack z⟩::rest) out

#print axioms Attempt
#print axioms Chain
#print axioms invoice

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
