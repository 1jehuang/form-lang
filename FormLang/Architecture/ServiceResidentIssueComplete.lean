import FormLang.Architecture.ServiceResidentIssueDrain
import FormLang.Architecture.ServiceResidentSubmitSweep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)

/-- The live intake is used once. Subsequent approved batches start on the
reached machine after the first miss. Neither a reset nor a chosen split is needed. -/
theorem complete {ram h y b bs es u input output origin}
    (wire : Session input output h (b::bs) es u)
    (rows : Controller.Live ram h.nonce h.start.count (bank h.start.accounts)
      ((play h.start b).entries.map Entry.frame) y)
    (act : Scheduler.Active y (Sys.Kernel.rec h.start.cursor) b.mask)
    (cnt : ServicePilotRecurring.counter y = 0) (f : Controller.Inputs)
    (keep : Kept origin y) :
    ∃ z rs xs a k, Completion ram f h origin y b bs es u z rs xs a k := by
  obtain ⟨_,cur,legal⟩ := Sys.KReady.Progress.session_order wire
  obtain ⟨rs,tr,_⟩ := Sys.KReady.Progress.rounds_exist (show 15 < 16 by decide) legal
  rw [← cur] at tr
  cases wire with
  | run _ d =>
    cases d with
    | @turn _ _ _ _ _ tail _ ok rest =>
      cases tr with
      | @cons _ _ _ r rs _ valid frag no sched =>
        have hi : h.start.cursor < 16 := by change 15 < 16; decide
        obtain ⟨_,_,order,_,eq,le⟩ := Sys.KReady.Progress.drain_play (b := b)
          (xs := r.hits) (last := r.last) hi ⟨frag,no⟩
        obtain ⟨mid,xs,a,j,first⟩ := sweep (play_history h.start b) ok.room rows
          (by rw [cnt]; exact Nat.zero_le _) act frag no order f keep
        have table := first.table
        have rounds := Rounds.cons valid frag no sched
        rw [eq] at table sched
        obtain ⟨z,ys,c,l,next⟩ := drain rest le first.live table first.count sched f first.kept
        exact ⟨z,r::rs,xs++ys,a+c,j+l,rounds,⟨r,rs,mid,xs,ys,a,c,j,l,tail,rfl,rfl,rfl,rfl,rfl,
          first,next⟩,next.live,next.kept,first.billed.append next.measure,next.terminal⟩

#print axioms complete

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
