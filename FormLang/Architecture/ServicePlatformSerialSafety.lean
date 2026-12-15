import FormLang.Architecture.ServicePlatformSerialTransfer
import FormLang.Architecture.ServicePlatformSerialFinish
import FormLang.Architecture.ServicePlatformSerialCosts
import FormLang.Architecture.ServicePlatformSerialCharge
import FormLang.Architecture.ServicePlatformSerialReads
import FormLang.Architecture.ServicePlatformSerialCuts

/-! Invert a successful finite execution without assuming anything about
subsequent UART availability. The bounded-ready completion is used only
as a proof witness. The observed inputs and outputs are unchanged. -/
namespace FormLang.Architecture.ServicePlatformSerialSafety
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Backend.X64StagedRun (wire)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within Uart)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformRun (Started)
open ServicePlatformFinalRun (End)
open ServicePlatformFinal (Complete total)
open ServicePlatformDoneLive (start Off)
open ServicePlatformDoneStep (Path step)
open ServicePortLog (writes)
open ServicePlatformTerminalRun (run)
open ServicePlatformSerialBudget (Costs)
open ServicePlatformTerminalReply (release)
open ServicePlatformTerminal (Finished Kept)
open ServicePlatformQueue (cursor)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {s : Schedule} {last : Batch} {t : Tenant} {r : End}
variable {b : ByteArray} {regs : Sys.KAdmission.Mem} {u : S} {rs : List ServiceDma.Reply}
  {f n g l i : Nat}

theorem recover (h : ServicePlatform.Handoff initial ram) (ready : ServiceModeSwitch.Ready mode)
    (retire : BootInterrupt.Hook) (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ∃ good, (∀ q, q < u.reads → good q = lsr q) ∧
      ∃ (p : ServiceRun.Pair staged (u.reads+1) good), ∃ x k r,
        Started ram mode scratch gf retire p x k ∧
        Finished ram x scratch gf retire p k u.reads s last t r u ∧
        rs = r.replies ∧ s.length = k+49 ∧ f = 60 ∧ n = p.a.m ∧ g = 62 ∧ l = p.d.m ∧
        i = ServicePlatformDone.fuel p u.reads := by
  obtain ⟨good,w,same⟩ := ServicePlatformSerialExtend.bound lsr u.reads
  obtain ⟨p,x,k,j,r,st,_,d,e,checks⟩ := ServicePlatformSerialFinish.of_run h ready retire w
    (ServicePlatformSerialTransfer.complete ok same)
  have eq := d.out.reads
  subst j
  exact ⟨good,same,p,x,k,r,st,d,e,checks⟩

/-- Soundness is universal over both UART availability and instruction
budgets. The job slots are inactive, but the CPU is not claimed scrubbed. -/
structure Safe (ram : Bytes) (lsr : Nat → Nat) (s : Schedule) (last : Batch)
    (k f n g l i : Nat) (u : S) (rs : List ServiceDma.Reply) : Prop where
  length : s.length = k+49
  guests : f = 60 ∧ g = 62
  costs : Costs lsr u.reads n l i
  subtotal : total k n l + i = k+24460+3*u.reads
  release : ServicePlatformTerminalReply.release u = some (some 42,some 255)
  wire : writes u.log = Backend.X64StagedRun.wire
  out : u.log.getLast? = some (.wr 0xf4 16)
  events : ServicePlatformSerialReads.polls u.log = u.reads ∧ u.log.length = u.reads + 120
  retained : Kept ram s last u
  replies : rs = (ServiceDma.run (requests last s) ram).2

theorem safe (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    Safe ram lsr s last k f n g l i u rs := by
  obtain ⟨good,same,p,y,q,r,st,d,rsEq,len,fEq,nEq,gEq,lEq,iEq⟩ :=
    recover h ServiceModeSwitch.witness ServiceResume.silent ok
  obtain ⟨_,rfl⟩ := launch.unique (st.launch ram gf)
  subst n l i
  have cost : Costs lsr u.reads p.a.m p.d.m (ServicePlatformDone.fuel p u.reads) :=
    ServicePlatformSerialCosts.move (ServicePlatformSerialBudget.actual d.prior)
      (fun a ha => by rw [same a ha])
  exact ⟨len,⟨fEq,gEq⟩,cost,d.subtotal,d.reply,d.out.written,d.out.event,
    ServicePlatformSerialReads.total d.prior d.out,d.preserved,rsEq.trans d.prior.replies⟩

/-- Both answers refer to the requests loaded before initial execution. -/
theorem native (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ∃ a d, release u = some (some a,some d) ∧
      ServicePlatformRun.Native .a (ServicePlatformRun.payload ram .a) a ∧
      ServicePlatformRun.Native .b (ServicePlatformRun.payload ram .b) d := by
  obtain ⟨_,_,_,_,_,_,_,d,_⟩ := recover h ServiceModeSwitch.witness ServiceResume.silent ok
  obtain ⟨a,b,ea,eb,na,nb⟩ := ServicePlatformRun.response h d.out.released
  exact ⟨a,b,by rw [d.reply,← ea,← eb],na,nb⟩

#print axioms recover
#print axioms safe
#print axioms native
end FormLang.Architecture.ServicePlatformSerialSafety
