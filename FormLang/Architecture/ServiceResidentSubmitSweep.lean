import FormLang.Architecture.ServiceResidentEnrollDrain
import FormLang.Architecture.ServiceResidentLoop

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)
open Sys.KReady.Progress (Round Rounds)
open Controller

/-- Fixed 64-bit resident projection from the active first batch, without
another intake. No hardware or C reachability is asserted. -/
structure Completion (ram : BootByteWalk.Bytes) (f : Controller.Inputs) (h : Header)
    (y : XSt) (b : Batch) (bs : List Batch) (es : List Entry) (u : State)
    (z : XSt) (k : Nat) : Prop where
  path : ∃ (r : Round) (rs : List Round) (mid : XSt) (j l : Nat) (tail : List Entry),
    Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) (r::rs) (Sys.Kernel.rec u.cursor) ∧
    es = (play h.start b).entries ++ tail ∧ k = j+l ∧
    Controller.Swept ram f h.nonce y r.hits r.last (play h.start b).entries
      (play h.start b).after.count (bank (play h.start b).after.accounts) mid j ∧
    Controller.Drained ram f h (play h.start b).after mid bs rs tail u z l
  live : Controller.Live ram h.nonce u.count (bank u.accounts) [] z
  measure : Controller.Measured y es z k
  terminal : Controller.Terminal z

theorem sweep {ram h y b bs es u input output}
    (wire : Session input output h (b::bs) es u)
    (rows : Controller.Live ram h.nonce h.start.count (bank h.start.accounts)
      ((play h.start b).entries.map Entry.frame) y)
    (act : Scheduler.Active y (Sys.Kernel.rec h.start.cursor) b.mask)
    (cnt : ServicePilotRecurring.counter y = 0) (f : Controller.Inputs) :
    ∃ z k, Completion ram f h y b bs es u z k := by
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
        obtain ⟨mid,j,first⟩ := Controller.sweep (play_history h.start b) ok.room rows
          (by rw [cnt]; exact Nat.zero_le _) act frag no order f
        have table := first.table
        have rounds := Rounds.cons valid frag no sched
        rw [eq] at table sched
        obtain ⟨z,l,next⟩ := Controller.loop rest le first.live table first.count sched f
        exact ⟨z,j+l,⟨r,rs,mid,j,l,tail,rounds,rfl,rfl,first,next⟩,next.live,
          first.billed.append next.measure,next.terminal⟩

#print axioms sweep
end FormLang.Architecture.ServiceResidentWitnessElf.Submit
