import FormLang.Architecture.ServiceResidentOuterServed
import FormLang.Architecture.ServiceResidentOuterObserved
import FormLang.Architecture.ServiceResidentOuterPair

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

variable {ram : Bytes} {x : XSt} {f : Controller.Inputs} {st d : Status} {j : Nat}
  {h : Header} {bs : List Batch} {t : Sys.KResident.Stream.Trace} {u : Sys.KResident.State}
  {n : Book} {v : Enroll.S}

/-- No execution premise on startup or terminal cleanup. The schedule only
has to supply the exact CPU counts for these two finite windows. -/
theorem windows (contract : Enroll.Fabric.Contract ram x)
    (paid : Enroll.Fabric.Paid ram x f st d j h bs t u n v) (ie : Bool)
    (q : List Pulse) (time : ticks q = Enroll.price v.reads h) :
    ∃ s out rs y k, Enroll.Fabric.execute x ie st d q = some (.header s,out) ∧
      Served ram x f st j h bs t u n q s out rs y k := by
  obtain ⟨run,live,rs,y,k,done⟩ := paid.all ie q time
  exact ⟨_,_,rs,y,k,run,serve live (atPrefix contract run) done⟩

/-- Conversely, a completed header actually observed on the mixed machine
has the exact charged continuation. No advance knowledge of its clock. -/
theorem reached (contract : Enroll.Fabric.Contract ram x)
    (paid : Enroll.Fabric.Paid ram x f st d j h bs t u n v) {ie q s out}
    (run : Enroll.Fabric.execute x ie st d q = some (.header s,out)) (pc : s.pc = 0x11e428) :
    ticks q = Enroll.price s.reads h ∧ ∃ rs y k, Served ram x f st j h bs t u n q s out rs y k := by
  obtain ⟨clock,trace,live,rs,y,k,done⟩ := observed contract paid run pc
  exact ⟨clock,rs,y,k,serve live trace done⟩

#print axioms windows
#print axioms reached

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
