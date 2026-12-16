import FormLang.Architecture.ServiceResidentGateTrace
import FormLang.Architecture.ServiceResidentGateNative
import FormLang.Architecture.ServiceResidentGateHead
import FormLang.Architecture.ServiceResidentGateUnique
import FormLang.Architecture.ServiceResidentGateProbeBound

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)
open Sys.KResident hiding Bytes
open Sys.KReady.Progress (Call Round Rounds)
open BootByteWalk (Bytes)

/-- The first native return admits the scheduled head in the fixed 64-bit
resident projection. The bounds count projected steps, not hardware cycles. -/
theorem first {ram f h y v b bs es u z k} (p : Submit.Picked h b y v)
    (a : Submit.Completion ram f h (Enroll.machine y) b bs es u z k)
    (text : Text (Enroll.machine v).m.mem) :
    ∃ e tail c w q r j s t out n, (play h.start b).entries = e::tail ∧
      Scheduler.Pick (Enroll.machine y) w b.mask c ∧ c.owner = e.frame.owner ∧
      c.probes = e.frame.owner+1 ∧ 56 ≤ 40+16*c.probes ∧ 40+16*c.probes ≤ 296 ∧
      Sys.KReady.X64.Native (Submit.translated (Enroll.machine y) (Enroll.machine v)) r q
        c.cost (22+16*c.probes) ∧ r.m.mem (r.r RSP) = 0x11e550 ∧
      Accepted (exec1 .ret r) w e.frame.owner ∧
      Controller.Delivery ram f h.nonce j s t (tail.map Entry.frame) w e out n := by
  obtain ⟨e,tail,c,w,q,r,eq,pick,owner,native,ra,g,idx,post,txt,mp,_⟩ := picked p text
  obtain ⟨_,_,d,_,_,out,_,j,s,t,n,_,_,_,_,_,rounds,hits,⟨_,other⟩,own,delivery,_⟩ := head a eq
  obtain ⟨rfl,_,same⟩ := unique pick other
  have dist := distance rounds hits
  obtain ⟨lo,hi⟩ := probes rounds hits
  refine ⟨e,tail,c,w,q,r,j,s,t,out,n,eq,pick,owner,by rw [same,dist,own],by omega,by omega,
    native,ra,⟨txt,mp,g,idx.trans owner,post,?_⟩,delivery⟩
  rw [post]
  exact passed txt mp g

#print axioms first
end FormLang.Architecture.ServiceResidentWitnessElf.Gate
