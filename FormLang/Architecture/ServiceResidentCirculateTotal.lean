import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFrame
import FormLang.Architecture.ServiceResidentCirculateSelect
import FormLang.Architecture.ServiceResidentCirculateIssue
import FormLang.Architecture.ServiceResidentCirculateOverflow
import FormLang.Architecture.ServiceResidentCirculateContinue
import FormLang.Architecture.ServiceResidentCirculateCursor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

/-- Consume the ledger history using the actual CALL and ACK memories.
The schedule supplies only a finite drain and row order. Its pure tail
is never executed if the current acknowledgement or sequence fails. -/
theorem total {endN} (hist : History n s es endN t) (p : Boundary ram origin h n s es x)
    (ring : Scheduler.Active x ptr m) (frag : Fragment 16 64 ptr (maskFlag m) cs last)
    (miss : last.output.regs 20 = 0)
    (order : es.map (fun a => a.frame.owner) = cs.map Call.owner)
    (mode : es = [] → first = false) (f : Controller.Inputs) (u w : Status) (io : Channels) :
    ∃ rows out, Chain ram origin h f u w n s es first x io rows out := by
  induction hist generalizing first x io ptr m cs with
  | nil n s =>
    have := mode rfl
    subst first
    cases cs with
    | cons => contradiction
    | nil =>
      cases frag with
      | stop inv =>
        obtain ⟨i,hi,rfl⟩ := ring.index
        obtain ⟨y,idle⟩ := Advance.empty p.armed.code p.armed.sp p.armed.zero p.ports ring inv miss
        rw [← ring.mask] at idle
        exact ⟨_,_,.done p hi idle⟩
  | @cons n s packet r a es endN t step hist ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      cases frag with
      | step inv yes tail =>
        let e := Entry.mk packet (n+1) r (a packet.owner)
        obtain ⟨owner,order⟩ := List.cons.inj order
        have idx : c.owner = e.frame.owner := owner.symm
        rw [← ring.mask] at inv tail
        have src : Scheduler.Active x ptr (x.r 13) := by rw [ring.mask]; exact ring
        obtain ⟨y,scan⟩ := p.select src inv yes first
        have pre := p.picked scan.pick
        by_cases room : n+1 < 2^64
        · have gate := scan.hit
          rw [idx] at gate
          obtain ⟨r',job,old,post,pending⟩ := pre.issue step rfl rfl gate room f
          obtain ⟨k,endAt,ex⟩ := Refusal.exchange pre.armed.toAnchor job.source u w io.reads io.rx io.sent
          have sm : y.r 13 < 2^16 := scan.pick.mask.symm ▸ src.small
          have att : Attempt ram origin h f u w n s es ⟨first,x,io,c,y,e,r',k,endAt⟩ :=
            ⟨p,scan,idx,sm,rfl,room,job,old,pending,ex⟩
          rcases Resume.terminal ex with erased | ⟨z,rfl⟩
          · exact ⟨_,_,.refused att erased⟩
          have ready := pre.resume job pending ex room
          rw [post] at ready
          obtain ⟨table,fragment⟩ := rest src inv yes scan.pick tail
          rw [idx] at table fragment
          have next := active job ex sm table
          obtain ⟨rows,out,chain⟩ := ih ready next fragment order (fun _ => rfl) (after z)
          rw [post.symm] at chain
          exact ⟨_,_,.more att chain⟩
        · have top : n = 2^64-1 := by have := p.fit; omega
          obtain ⟨bad,b,full,recov⟩ := pre.full top rfl u w io
          subst n
          exact ⟨_,_,.full p scan idx full recov⟩

#print axioms total

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
