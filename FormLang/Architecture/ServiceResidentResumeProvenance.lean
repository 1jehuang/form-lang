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

/-- In the fixed 64-bit resident projection, the original relay preserves the
reset object at the selected occurrence, even when owners repeat. -/
theorem original {ram cpu plan origin ie st d irq q v rs h b y f bs t u n j last rounds xs a k} {i : Nat} {e}
    (boot : Startup.Run ram cpu plan origin)
    (actual : Relay.execute origin ie st d irq q = some (.active v,rs))
    (pick : Submit.Picked h b y v)
    (result : Issue.Result ram origin f h b bs t u n st j y v last rounds xs a k)
    (row : t.entries[i]? = some e) : ∃ x, xs[i]? = some x ∧ Reclaim.Object x.m.mem := by
  have history := (Reclaim.initial boot actual pick result).completion result.path
  exact Packet.Each.atIndex history.1 row

#print axioms original
end FormLang.Architecture.ServiceResidentWitnessElf.Resume
