import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFlight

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

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

theorem Attempt.execute (p : Attempt ram origin h f u w n s es row) (ie : Bool) (irq : Mask.Supply) :
    Advance.run (cost row.first row.call) (start row.first row.input) = some (.gate (Packet.entry row.sel)) ∧
    Resume.Flight ram origin ie u w irq (f n) row.sel row.entry row.report row.io
      (Resume.latch (.issue row.io (Packet.entry row.sel))) (Repeat.toll row.sel row.entry) ∧
    Resume.wire origin ie u w irq row.ticks (Resume.stop row.io row.report) = some row.last ∧
    Refusal.Terminal row.last :=
  ⟨p.scan.route.path, flight p.job origin ie u w irq row.io, p.exchange.execute ie irq⟩

theorem Attempt.branch (p : Attempt ram origin h f u w n s es row) {z} (ok : row.last = .ack z) :
    start false (Echo.machine z) = Advance.start z ∧ z.mask = Advance.remaining row.sel row.entry ∧
    z.sp = 0x11af90 ∧ z.bp = row.entry.frame.owner ∧ z.r12 = 0x3f8 := by
  have ack := p.exchange
  rw [ok] at ack
  obtain ⟨mask, _, regs⟩ := p.job.endpoint ack p.small
  exact ⟨ack_start p.job ack p.small, mask, regs⟩

#print axioms Attempt.execute
#print axioms Attempt.branch

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
