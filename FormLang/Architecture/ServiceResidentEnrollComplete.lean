import FormLang.Architecture.ServiceResidentEnrollClose
import FormLang.Architecture.ServiceResidentPrice
import FormLang.Architecture.ServiceResidentReviewPlan

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResident ServiceResident.Raw Sys.KResident.Review
open Sys.KReady.Progress (Round Rounds Agreement)
open Sys.Kernel (rec)
open ServicePilotRecurring (counter)
open ServiceResidentCalls (work)

/-- The counted guest slices, scheduler work and terminal return all use
the state reached from the live header. They are separate measures, not
a cycle bound on the rest of the fixed-form controller projection. -/
structure Complete (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (h : Header) (bs : List Batch) (t : Stream.Trace) (u : Sys.KResident.State)
    (n : Book) (st : Status) (j : Nat) (v : S) (rs : List Round) (y : XSt) (k : Nat) : Prop where
  rounds : Rounds (rec 15) (bs.map Batch.mask) rs (rec u.cursor)
  order : Agreement bs t.entries u rs (rec u.cursor)
  scheduler : Scheduler.cost (rs.flatMap Round.calls) ≤ 886*bs.length
  body : Controller.Drained ram f h h.start (machine v) bs rs t.entries u y k
  invoked : counter y = (t.entries.filterMap work).length
  numbered : y.m.mem 0x11b400 = t.entries.length
  slices : k = ((t.entries.filterMap work).map ServiceResident.price).sum ∧
    4163*counter y ≤ k ∧ k ≤ 4164*counter y + 50*(t.entries.map Entry.charge).sum ∧
    k ≤ 16960*counter y
  stage : Controller.CleanStage y
  available : Cleanup.Chain ram f h.nonce t.entries y
  done : Shutdown x y (Traffic.schedule h bs) st j
  rows : ∀ i, i < 16 → Admission.account Admission.bankLayout
    (Return.afterRet (returnState y (st (j-1)))) i = (view n i).account
  terminal : ServiceResidentBus.Certified (Return.afterRet (returnState y (st (j-1)))) 0x1003da true 20524

theorem Prepared.complete {ram x h m xs u n bs t v st j} (a : Prepared ram x h v)
    (verified : Grant.Verified h m xs u n bs t) (f : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    ∃ rs y k, Complete ram x f h bs t u n st j v rs y k := by
  obtain ⟨rs,y,k,tr,run⟩ := a.drain verified.run f
  obtain ⟨clean,chain,shut,cert⟩ := a.closed verified.run run w
  have count := run.measure.count
  rw [a.zero,Nat.zero_add] at count
  refine ⟨rs,y,k,tr,Sys.KReady.Progress.session_matches verified.run tr,
    (Scheduler.costs verified.run tr).2,run,count,run.live.seq.trans verified.run.numbers.1,
    drained_price run a.zero,clean,chain,shut,?_,cert⟩
  intro i hi
  have row := run.live.held i hi
  exact row.trans (verified.balance i).symm

#print axioms Prepared.complete

theorem complete {ram x h m xs u n bs t v st j} (a : Installed ram x h v)
    (verified : Grant.Verified h m xs u n bs t) (f : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    ∃ rs y k, Complete ram x f h bs t u n st j v rs y k :=
  a.prepared.complete verified f w

#print axioms complete

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll