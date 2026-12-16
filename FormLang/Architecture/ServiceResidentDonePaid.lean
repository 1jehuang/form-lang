import FormLang.Architecture.ServiceResidentDoneClassify
import FormLang.Architecture.ServiceResidentDoneSchedule
import FormLang.Architecture.ServiceResidentDonePlain
import FormLang.Architecture.ServiceResidentDoneCutBound
import FormLang.Architecture.ServiceResidentDoneFast

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open ServiceResident.Grant
open Sys.KResident.Review (Book)

/-- The two mask positions and return price are fixed by the serial
receipt. The IRQ tape and the external events during enrollment are not. -/
def stopCost (i lo hi j : Nat) (st : Status) :=
  Mask.acceptedCost (lo-i) (hi-lo) + bill st hi j true 12

structure Paid (ram : BootByteWalk.Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (tr : Stream.Trace) (u : Sys.KResident.State)
    (book : Book) (s : S) (lo hi : Nat) : Prop where
  header : Enroll.Fabric.Paid ram x inputs st d j h [] tr u book s
  check : Mask.Checked ram x inputs st d j h [] tr u book s lo hi
  iff_irq : ∀ f ie, (∃ k t, launch x ie st d f k = some t ∧ Terminal t) ↔
    Mask.Enough f s.reads (lo-s.reads-1)
  sent : ∀ f, Mask.Enough f s.reads (lo-s.reads-1) →
    ∃ t, Reply x st d f s (stopCost s.reads lo hi j st) j true (Traffic.send (done 0)) t ∧
      t.rx = (Traffic.stream false (Traffic.schedule h [])).length ∧
      t.sent = Traffic.stream true (Traffic.schedule h []) ∧
      ∀ ie, Finished x ie st d f (Enroll.price s.reads h + (stopCost s.reads lo hi j st + 20524))
        (.scrub t (last t true))
  mixed : ∀ f, Mask.Enough f s.reads (lo-s.reads-1) →
    ∀ ie q, ServiceResidentBus.ticks q = Enroll.price s.reads h →
      let z := Nonce.Shared.traffic x q
      let r := Enroll.Fabric.overlay z.1 s
      Enroll.Fabric.execute x ie st d q = some (.header r,z.2) ∧
      ∃ v t, Mask.Continued ram x inputs st d j h [] tr u book r lo hi f v ∧
        Reply x st d f r (stopCost s.reads lo hi j st) j true (Traffic.send (done 0)) t ∧
        t.base.m.mem = v.base.m.mem

theorem paid {ram cpu plan x inputs st d j ops h tr u book}
    (boot : Startup.Run ram cpu plan x) (a : Masked ram x inputs st d j ops .stopped h [] tr u book) :
    ∃ s lo hi, Paid ram x inputs st d j h tr u book s lo hi := by
  obtain ⟨s,lo,hi,header,same⟩ := a.first rfl
  have chk := uniform header.start same
  have live := prepared boot header.start
  have send := fun f en => live.checked chk (f := f) en
  refine ⟨s,lo,hi,header,chk,?_,?_,?_⟩
  · intro f ie
    constructor
    · rintro ⟨k,t,r,out⟩
      apply Classical.byContradiction
      intro missing
      obtain ⟨n,v,p⟩ := chk.missing f missing
      exact unavailable header.start p ie k t r out
    · intro en
      obtain ⟨_,t,_,ans,_⟩ := send f en
      exact ⟨_,_,ans.toEnd.whole header.start ie⟩
  · intro f en
    obtain ⟨_,t,_,ans,_⟩ := send f en
    obtain ⟨_,rx,tx⟩ := ans.wire header.start
    exact ⟨t,ans,rx,tx,ans.toEnd.finished header.start⟩
  · intro f en ie q k z r
    obtain ⟨run,c⟩ := same ie q k
    exact ⟨run,(entry boot run c.live.installed).checked c en⟩

#print axioms paid

end FormLang.Architecture.ServiceResidentWitnessElf.Done