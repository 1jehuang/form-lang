import FormLang.Architecture.ServiceResidentSubmitFirst

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident
open Sys.KReady.Progress (Round Rounds)

/-- The first delivery and its linked continuations in the fixed 64-bit
resident projection. This asserts no hardware or C reachability. -/
theorem head {ram f h y b bs es u z k e tail}
    (a : Submit.Completion ram f h y b bs es u z k)
    (eq : (play h.start b).entries = e :: tail) :
    ∃ r rs c cs w v mid j s t n ops l d more cost,
      Rounds (Sys.Kernel.rec 15) ((b::bs).map Batch.mask) (r::rs) (Sys.Kernel.rec u.cursor) ∧
      r.hits = c :: cs ∧ (∃ m, Scheduler.Pick y w m c) ∧ c.owner = e.frame.owner ∧
      Controller.Delivery ram f h.nonce j s t (tail.map Entry.frame) w e v n ∧
      Controller.Sweep ram f h.nonce r.last (Controller.complete v e.frame.owner) cs tail mid ops l d ∧
      Controller.Drained ram f h (play h.start b).after mid bs rs more u z cost := by
  obtain ⟨r,rs,mid,_,cost,more,rounds,_,_,sw,rest⟩ := a.path
  have steps := sw.steps
  generalize Controller.receipts _ _ _ = traffic, Scheduler.cost _ = ticks at steps
  generalize hits : r.hits = calls at steps
  rw [eq] at steps
  cases steps with
  | step _ pick owner delivery sweep =>
    exact ⟨r,rs,_,_,_,_,mid,_,_,_,_,_,_,_,more,cost,rounds,hits,⟨_,pick⟩,owner,
      delivery,sweep,rest⟩

#print axioms head
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
