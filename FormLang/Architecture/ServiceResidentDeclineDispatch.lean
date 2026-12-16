import FormLang.Architecture.ServiceResidentDeclineIndex
import FormLang.Architecture.ServiceResidentDeclineSequence
import FormLang.Architecture.ServiceResidentDeclineSource
import FormLang.Architecture.ServiceResidentDeclineEntry
import FormLang.Architecture.ServiceResidentDeclineApart

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- The split point is the real first nonempty-mask branch. A complete packet
trace is not an approval. Rejection is possible even after publishing rows. -/
structure Dispatch (ram : BootByteWalk.Bytes) (x : XSt) (ie : Bool) (st d : Status)
    (f : Mask.Supply) (q : List Pulse) (s : S) (h : Header) : Prop where
  source : ∃ p k, Enroll.Started ram x st d h p ∧ Done.Entry ram x h p ∧
    Done.Decision ram x h st d f p k s ∧ ticks q = Enroll.price p.reads h + k
  launch : Done.Bus.Limit x ie st d f (ticks q) (.active s)
  pc : s.pc = 0x11e4c0
  text : Text s.base.m.mem
  fixed : Enroll.Fabric.Fixed x s
  route : (∃ b j y v, Opening ram x h b st d s j ∧ Loaded ram x h b st d s j y v ∧
      Segment ram x ie st d f q (price b s.reads j) s v) ∨
    ∃ k u v, Rejected ram x h st d s k u v ∧ Segment ram x ie st d f q k s u

theorem route_at {ram cpu plan x ie st d f q s} (boot : Startup.Run ram cpu plan x)
    (path : Done.launch x ie st d f (ticks q) = some (.active s)) (pc : s.pc = 0x11e4c0) :
    ∃ h, Dispatch ram x ie st d f q s h := by
  obtain ⟨h,p,k,a,live,dec,time⟩ := observed boot path pc
  obtain ⟨ready,mask,cx,bx,data,nz,fit,sub,r⟩ := selected a live dec pc
  obtain ⟨text,fx⟩ := starting boot path
  have start : Done.Bus.Limit x ie st d f (ticks q) (.active s) := by
    rw [time]
    exact Done.Bus.limit boot ((reached a dec pc).2.2.2 ie)
  refine ⟨h,⟨p,k,a,live,dec,time⟩,start,pc,text,fx,?_⟩
  rcases classify h s.bp nz fit sub st d s.reads s.rx with
    ⟨j,b,ok,eq,w,src⟩ | ⟨j,ps,lane,xs,bad⟩
  · have o : Opening ram x h b st d s j :=
      ⟨ready,ok,pc,cx,bx,data,eq.symm,r.trans eq.symm,position a dec pc,w,src⟩
    obtain ⟨y,v,z⟩ := o.load text
    exact .inl ⟨b,j,y,v,o,z,segment boot start rfl pc z.path⟩
  · obtain ⟨k,u,v,z,_⟩ := bad.aborted ready text mask pc cx bx data
    exact .inr ⟨k,u,v,z,segment boot start rfl pc z.path⟩

#print axioms route_at

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
