import FormLang.Architecture.ServiceResidentIssueIdle
import FormLang.Architecture.ServiceResidentIssueStep
import FormLang.Architecture.ServiceResidentIssueAgain
import FormLang.Architecture.ServiceResidentIssueRetained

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
open Sys.KServiceSession
open Sys.KReady.Progress (Fragment maskFlag)
open ServiceResidentCalls (work)
open Controller (Live Measured)

private theorem more {x n e z k} (cnt : counter x ≤ n) (billed : Measured x [e] z k) : counter z ≤ n+1 := by
  have bound : ([e].filterMap work).length ≤ 1 := List.length_filterMap_le _ _
  rw [billed.count]; omega

/-- Thread the actual post-service CPU through a whole ordered batch. The
reference delivery supplies the logical row and reply, not the next CPU. -/
theorem sweep {ram nonce n s es endN t x p m cs last origin} (hist : History n s es endN t) (room : endN < 2^64)
    (l : Live ram nonce n s (es.map Entry.frame) x) (cnt : counter x ≤ n)
    (active : Scheduler.Active x p m) (frag : Fragment 16 64 p (maskFlag m) cs last)
    (no : last.output.regs 20 = 0) (eq : es.map (fun a => a.frame.owner) = cs.map Call.owner)
    (f : Controller.Inputs) (keep : Kept origin x) :
    ∃ z xs a k, Swept ram f nonce origin x cs last es endN t z xs a k := by
  induction hist generalizing x p m cs with
  | nil =>
    cases cs with
    | cons => contradiction
    | nil =>
      cases frag with
      | stop a =>
        obtain ⟨z,done⟩ := idle l cnt active a no f keep
        exact ⟨z,_,_,_,done⟩
  | @cons n s packet r a es endN t st hist ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases frag with
      | step inv yes rest =>
        let e := Entry.mk packet (n+1) r (a packet.owner)
        obtain ⟨owner,order⟩ := List.cons.inj eq
        obtain ⟨u,pick⟩ := Scheduler.pick active l.sp inv yes
        have memory := l.transport pick.frame
        have fit : e.number < 2^64 := by
          change n+1 < 2^64; have := hist.numbers.1; omega
        obtain ⟨v,k,d⟩ := Controller.deliver (e := e) (fs := es.map Entry.frame) memory
          (pick.index.trans owner.symm) st rfl fit rfl f
        have idx : c.owner = e.frame.owner := owner.symm
        obtain ⟨q,r',leaf,ra,g,i,mem,code,map,path⟩ := Gate.returned (guard keep.code) l.sp pick
        have hit : Gate.Accepted (exec1 .ret r') u e.frame.owner := ⟨code,map,g,i.trans idx,mem,path⟩
        have o : At ram f nonce u e :=
          ⟨⟨keep.code.frame pick.frame,⟨_,hit⟩,⟨_,_,_,_,_,_,d⟩⟩,keep.fits.frame pick.frame⟩
        obtain ⟨y,checked⟩ := o.1.checked
        obtain ⟨w,b,j,paid⟩ := settle o checked d
        have gp := pick.after
        rw [idx] at gp
        obtain ⟨live,next⟩ := paid.next gp pick.mask
        have bound := more (n := n) (by rw [pick.frame.count]; exact cnt)
          (paid.measure (by rw [pick.frame.count]; exact cnt))
        rw [idx,← Scheduler.unmark_flags active.small] at rest
        obtain ⟨z,xs,cost,time,tail⟩ := ih room live bound next rest order (keep.after pick paid)
        exact ⟨z,_,_,_,cons l cnt pick idx ⟨q,r',leaf,ra,hit⟩ o paid tail⟩

#print axioms sweep

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
