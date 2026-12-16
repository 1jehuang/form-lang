import FormLang.Architecture.ServiceResidentOuterPost
import FormLang.Architecture.ServiceResidentOuterSweep
import FormLang.Architecture.ServiceResidentOuterReturn
import FormLang.Architecture.ServiceResidentFabricPaid

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

open ServicePilotWirePoll (Status)
open ServiceResidentBus (Pulse events ticks)
open Hardware.ServiceDma (Reply)
open Sys.KResident (Header Batch)
open Sys.KResident.Review (Book)
open Sys.KReady.Progress (Round)
open ServiceResident (returnState)

/-- One mixed startup followed by a projected service loop. All later
terminal schedules start at its actual RET and keep the startup replies.
No device or walk requests are inserted within the loop. An expired tick
is an alternative at a selected call, never a second cleanup after STOP. -/
structure Served (ram : Bytes) (x : XSt) (f : Controller.Inputs) (st : Status) (j : Nat)
    (h : Header) (bs : List Batch) (t : Sys.KResident.Stream.Trace) (u : Sys.KResident.State)
    (n : Book) (q : List Pulse) (v : Enroll.S) (out : List Reply)
    (rs : List Round) (y : XSt) (k : Nat) : Prop where
  live : Enroll.Installed ram x h v
  entered : Trace ram (events q) (bytes (Enroll.machine v)) out
  done : Enroll.Complete ram x f h bs t u n st j v rs y k
  calls : Segment ram f h.nonce (Enroll.machine v) t.entries y
  terminal : Post ram (events q) out (Return.afterRet (returnState y (st (j-1)))) 0x1003da true 20524

theorem serve {ram x f st j h bs t u n q v out rs y k}
    (live : Enroll.Installed ram x h v) (entered : Trace ram (events q) (bytes (Enroll.machine v)) out)
    (done : Enroll.Complete ram x f h bs t u n st j v rs y k) :
    Served ram x f st j h bs t u n q v out rs y k := by
  have calls := loop done.body.steps live.safe.1
  exact ⟨live,entered,done,calls,done.terminal,entered.move (calls.frame.trans (ret y _)).bytes⟩

#print axioms serve

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
