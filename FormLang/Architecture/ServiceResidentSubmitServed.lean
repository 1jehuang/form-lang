import FormLang.Architecture.ServiceResidentSubmitLoaded
import FormLang.Architecture.ServiceResidentSubmitFirst
import FormLang.Architecture.ServiceResidentSubmitNative
import FormLang.Architecture.ServiceResidentSubmitCharged
import FormLang.Architecture.ServiceResidentSubmitFinal
import FormLang.Architecture.ServiceResidentEnrollComplete

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResident ServiceResident.Raw Sys.KResident.Review
open Sys.KReady.Progress (Round Rounds Agreement)
open Sys.Kernel (rec)

/-- The scheduler uses its existing explicit warm projection. At the CALL
cut, reconcile both touched cache components, not just RAM and the stack. -/
structure Picked (h : Header) (b : Batch) (y v : S) : Prop where
  first : ∃ e tail c w, (play h.start b).entries = e::tail ∧
    Scheduler.Pick (machine y) w b.mask c ∧ c.owner = e.frame.owner ∧
    translated (machine y) (machine v) = Scheduler.enter .probe (machine y) ∧
    ∃ u r, Sys.KReady.X64.Native (translated (machine y) (machine v)) r u c.cost (22+16*c.probes) ∧
      r.m.mem (r.r RSP) = 0x11e550 ∧ w = Scheduler.takeFlag (exec1 .ret r)

/-- A first sweep whose input is the reached pre-argument state, then only
the remaining turns. Projected guest prices do not include the intake,
probe, serial wait, or cleanup clocks. -/
structure Served (ram : BootByteWalk.Bytes) (x : XSt) (f : Controller.Inputs)
    (h : Header) (b : Batch) (bs : List Batch) (t : Stream.Trace) (u : State)
    (n : Book) (st : Status) (j : Nat) (y v : S) (z : XSt) (k : Nat) : Prop where
  picked : Picked h b y v
  body : Completion ram f h (machine y) b bs t.entries u z k
  order : ∃ rs, Rounds (rec 15) ((b::bs).map Batch.mask) rs (rec u.cursor) ∧
    Agreement (b::bs) t.entries u rs (rec u.cursor) ∧ Scheduler.cost (rs.flatMap Round.calls) ≤ 886*(b::bs).length
  invoked : ServicePilotRecurring.counter z = (t.entries.filterMap ServiceResidentCalls.work).length
  numbered : z.m.mem 0x11b400 = t.entries.length
  slices : k = ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum ∧
    4163*ServicePilotRecurring.counter z ≤ k ∧ k ≤ 4164*ServicePilotRecurring.counter z + 50*(t.entries.map Entry.charge).sum ∧
    k ≤ 16960*ServicePilotRecurring.counter z
  stage : Controller.CleanStage z
  available : Cleanup.Chain ram f h.nonce t.entries z
  done : Shutdown x z (Traffic.schedule h (b::bs)) st j
  rows : ∀ i, i < 16 → Admission.account Admission.bankLayout
    (Return.afterRet (returnState z (st (j-1)))) i = (view n i).account
  terminal : ServiceResidentBus.Certified (Return.afterRet (returnState z (st (j-1)))) 0x1003da true 20524

theorem Loaded.served {ram x h b bs d s l y v m xs u n t st j}
    (a : Loaded ram x h b st d s l y v) (ok : b.Valid h h.start)
    (verified : Grant.Verified h m xs u n (b::bs) t) (f : Controller.Inputs)
    (w : Traffic.Walk st 0 (Traffic.schedule h (b::bs)) j true (Traffic.schedule h (b::bs))) :
    ∃ z k, Served ram x f h b bs t u n st j y v z k := by
  obtain ⟨z,k,path⟩ := sweep verified.run a.rows a.active a.zero f
  obtain ⟨stage,chain,shut,cert⟩ := path.closed a.savedFrame a.clean a.text verified.run w
  obtain ⟨r,rs,_,_,_,_,tr,_⟩ := path.path
  have count := path.measure.count
  rw [a.zero,Nat.zero_add] at count
  refine ⟨z,k,?_,path,⟨r::rs,tr,Sys.KReady.Progress.session_matches verified.run tr,
    (Scheduler.costs verified.run tr).2⟩,count,path.live.seq.trans verified.run.numbers.1,
    path.priced a.zero,stage,chain,shut,?_,cert⟩
  · obtain ⟨e,tail,c,w',head,pick,owner⟩ := path.first ok a.active
    refine ⟨e,tail,c,w',head,pick,owner,?_⟩
    obtain ⟨core,ax,dx,zf,cf,sp,rfl,rfl⟩ := a.link
    exact native sp pick
  · intro i hi
    exact (path.live.held i hi).trans (verified.balance i).symm

#print axioms Picked
#print axioms Served
#print axioms Loaded.served

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
