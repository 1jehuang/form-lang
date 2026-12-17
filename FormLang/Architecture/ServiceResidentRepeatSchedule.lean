import FormLang.Architecture.ServiceResidentRepeatEdges
import FormLang.Architecture.ServiceResidentRepeatCache
import FormLang.Architecture.ServiceResidentRepeatNative

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}

theorem locate (read : Refill.Loaded ram origin h i count bank s u w b j y v)
    {sel c} (pick : Scheduler.Pick (machine y) sel b.mask c)
    (ie : Bool) (u' w' : Status) (irq : Mask.Supply) :
    drive origin ie u' w' irq (40+16*c.probes) (enter v) =
      some (.issue (channels v) (Packet.entry sel)) := by
  rw [enter, cache read.scan]
  exact Repeat.scan (native read pick).2.path origin ie u' w' irq (channels v)

#print axioms locate
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
