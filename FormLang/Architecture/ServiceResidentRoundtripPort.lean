import FormLang.Architecture.ServiceResidentCirculate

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
/-- A drained batch at the live NEXT instruction. The I/O cursors and
output belong to the same stream as the preceding ACK. The bank records
only the sixteen accounts that can be addressed by the resident. -/
structure Port where
  index : Nat
  count : Nat
  bank : Bank
  cpu : XSt
  io : Channels

structure Ready (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (p : Port) : Prop where
  boundary : Boundary ram origin h p.count p.bank [] p.cpu
  table : Scheduler.Table p.cpu (Sys.Kernel.rec p.index) 0
  index : p.index < 16
  writer : Notify.Start origin p.cpu p.count

/-- A successful NEXT has transferred control, not reloaded the header. -/
structure Waiting (ram : BootByteWalk.Bytes) (origin : XSt) (h : Header) (p : Port) (s : S) : Prop where
  ready : Renew.Ready origin p.count s
  live : Controller.Live ram h.nonce p.count p.bank [] (machine s)
  table : Scheduler.Table (machine s) (Sys.Kernel.rec p.index) 0
  clean : Controller.CleanStage (machine s)
  credit : Credit (machine s) p.count
  enabled : s.r15 = h.enabled
  index : p.index < 16

#print axioms Port
#print axioms Ready
#print axioms Waiting

end FormLang.Architecture.ServiceResidentWitnessElf.Roundtrip
