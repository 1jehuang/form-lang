import FormLang.Architecture.ServiceResidentRepeatPartial

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KResident (History)
open Sys.KReady.Progress (Fragment)

/-- Every entry with a representable number is settled. On the first
unrepresentable one, run the fetched compare without invoking dispatch.
The pending list and the bank are those reached after that prefix. -/
theorem exhaust {ram nonce n s es endN t x p m cs last origin}
    (hist : History n s es endN t) (full : 2^64 ≤ endN) (fit : n < 2^64)
    (l : Controller.Live ram nonce n s (es.map Entry.frame) x)
    (active : Scheduler.Active x p m) (frag : Fragment 16 64 p (maskFlag m) cs last)
    (eq : es.map (fun a => a.frame.owner) = cs.map Call.owner)
    (f : Controller.Inputs) (keep : Issue.Kept origin x) (zero : x.r 14 = 0) :
    ∃ bad xs a k, Blocked ram origin f nonce n s x cs es bad xs a k := by
  induction hist generalizing x p m cs with
  | nil => exact (Nat.not_lt_of_ge full fit).elim
  | @cons n s packet r a es endN t step hist ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases frag with
      | step inv yes rest =>
        let e := Entry.mk packet (n+1) r (a packet.owner)
        obtain ⟨owner,order⟩ := List.cons.inj eq
        have idx : c.owner = e.frame.owner := owner.symm
        obtain ⟨u,pick⟩ := Scheduler.pick active l.sp inv yes
        obtain ⟨_,r',_,_,g,i,mem,code,map,path⟩ := Gate.returned (Issue.guard keep.code) l.sp pick
        have hit : Gate.Accepted (exec1 .ret r') u e.frame.owner := ⟨code,map,g,i.trans idx,mem,path⟩
        by_cases room : n+1 < 2^64
        · obtain ⟨_,_,d⟩ := Controller.deliver (e := e) (fs := es.map Entry.frame)
            (l.transport pick.frame) (pick.index.trans idx) step rfl room rfl f
          have o : Issue.At ram f nonce u e :=
            ⟨⟨keep.code.frame pick.frame,⟨_,hit⟩,⟨_,_,_,_,_,_,d⟩⟩,keep.fits.frame pick.frame⟩
          obtain ⟨_,checked⟩ := o.1.checked
          obtain ⟨_,b,_,paid⟩ := Issue.settle o checked d
          have gp := pick.after
          rw [idx] at gp
          obtain ⟨live,next⟩ := paid.next gp pick.mask
          rw [idx,← Scheduler.unmark_flags active.small] at rest
          have flag := (Refusal.advanced paid).trans ((Refusal.picked pick (pick.frame.sp.trans l.sp)).trans zero)
          obtain ⟨bad,xs,cost,time,tail⟩ := ih full room live next rest order (keep.after pick paid) flag
          exact ⟨bad,_,_,_,.hit pick idx o paid tail⟩
        · have top : n = 2^64-1 := by omega
          subst n
          obtain ⟨ready,live,clean,words,_⟩ := guarded l keep zero pick
          obtain ⟨bad,guard,regs,memory,armed⟩ := serial (i := e.frame.owner) ready live.seq fit
          rw [ite_eq_left rfl] at guard
          exact ⟨bad,_,_,_,.stop pick idx ⟨_,hit⟩ ⟨rfl,live,clean,words,guard,regs,memory,armed⟩⟩

#print axioms exhaust

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
