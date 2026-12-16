import FormLang.Architecture.ServiceResidentInterleaveContract
import FormLang.Architecture.ServiceResidentInterleaveAttain
import FormLang.Architecture.ServiceResidentInterleaveBranch
import FormLang.Architecture.ServiceResidentInterleaveSelected

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

open Sys.KResident hiding State Bytes
open Sys.KResident.Review (Book)
open ServiceResident.Grant

/-- Carry the charged projection from search entry without restoring a
pristine machine. The schedule may mark pages even after the last CPU tick. -/
structure Search (ram : Bytes) (x : XSt) (inputs : Controller.Inputs)
    (st d : Status) (j : Nat) (h : Header) (bs : List Batch) (tr : Stream.Trace)
    (u : Sys.KResident.State) (book : Book) (s : S) (lo hi : Nat) : Prop where
  header : Enroll.Fabric.Paid ram x inputs st d j h bs tr u book s
  check : Mask.Checked ram x inputs st d j h bs tr u book s lo hi
  available : ∀ ie f, (∃ q v rs, execute x ie st d f q = some (v,rs) ∧ Terminal v) ↔
    Mask.Enough f s.reads (lo-s.reads-1)
  selected : ∀ f, Mask.Enough f s.reads (lo-s.reads-1) →
    ∃ v, Mask.Continued ram x inputs st d j h bs tr u book s lo hi f v ∧
    ∀ ie, let n := Enroll.price s.reads h + Mask.acceptedCost (lo-s.reads) (hi-lo)
          Limit x ie st d f n (.active v) ∧ ∀ q, ticks q = n →
            let z := Nonce.Shared.traffic x q
            let r := overlay z.1 v
            execute x ie st d f q = some (.active r,z.2) ∧ r.pc = 0x11e4c0 ∧
            Mask.Selected d (overlay z.1 s) r ∧ (machine r).r 13 = Mask.requested bs ∧
            Traffic.Walk st r.reads (Mask.remainder h bs) j true (Mask.remainder h bs) ∧
            Enroll.Prepared ram x h r ∧ ∃ rs y k, Enroll.Complete ram x inputs h bs tr u book st j r rs y k

theorem search {ram cpu plan x inputs st d j h bs tr u book ops m xs}
    (boot : Startup.Run ram cpu plan x) (a : Masked ram x inputs st d j ops .stopped h bs tr u book)
    (verified : Verified h m xs u book bs tr) (more : bs ≠ [])
    (w : Traffic.Walk st 0 (Traffic.schedule h bs) j true (Traffic.schedule h bs)) :
    ∃ s lo hi, Search ram x inputs st d j h bs tr u book s lo hi := by
  obtain ⟨s,lo,hi,header,all⟩ := a.first rfl
  have c := uniform header.start all
  refine ⟨s,lo,hi,header,c,?_,?_⟩
  · intro ie f
    rw [attainable boot]
    constructor
    · rintro ⟨k,t,run,done⟩
      exact Classical.byContradiction fun absent => by
        obtain ⟨_,_,p⟩ := c.missing f absent
        exact unavailable header.start p ie k t run done
    · intro enough
      obtain ⟨v,sel⟩ := c.enough f enough
      have endAt := branch header.start sel more ie
      exact ⟨_,_,endAt.actual,endAt.done⟩
  · intro f enough
    obtain ⟨v,sel⟩ := c.enough f enough
    refine ⟨v,sel,?_⟩
    intro ie n
    have l := limit boot (branch header.start sel more ie)
    refine ⟨l,?_⟩
    intro q time z r
    have ready := prepared_overlay (sel.selected.prepared header.start.installed sel.run.path)
      (Enroll.Fabric.traffic_ready boot q)
    exact ⟨l.finish q time,l.trace.done,selected_overlay sel.selected z.1,sel.chosen,
      sel.suffix,ready,ready.complete verified inputs w⟩

#print axioms Search
#print axioms search

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
