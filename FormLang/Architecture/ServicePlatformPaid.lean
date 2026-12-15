import FormLang.Architecture.ServicePlatformPaidSend
import FormLang.Architecture.ServicePlatformPaidDone
import FormLang.Architecture.ServicePlatformPaidMiddle
import FormLang.Architecture.ServicePlatformPaidSelect
import FormLang.Architecture.ServicePlatformPaidExact
import FormLang.Architecture.ServicePlatformPaidExterior
import FormLang.Architecture.ServicePlatformPaidFinal
import FormLang.Architecture.ServicePlatformSettleRows
import FormLang.Architecture.ServicePlatformFinalClock

/-! Actual settled dispatch, peer restoration and final receipt on one state chain. -/
namespace FormLang.Architecture.ServicePlatformPaid
open Backend.X64 Backend.X64ShippedAccept BootByteWalk Hardware
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open BootSerialReturn (S Within)
open ServicePlatformDma (Schedule Batch requests)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntRun (Event)
open ServicePlatformExitReset (output)
open ServicePlatformFirstResume (Output)
open ServicePlatformFinalRun (End)
open ServicePlatformShimReturn (publish)
open ServicePlatformInvokePost (postAt)
open ServicePlatformExitRun (event eventAt)
open ServicePlatformExitGate (Delivered)
open ServicePlatformContinueCall (Entered)
open ServicePlatformFinalGate (Gate)
open ServicePlatformSettleDispatch (Sent dest count)
open ServicePlatformSettleStep (atPC)
open ServicePlatformFrontStep (start)
open ServicePlatformRun (Started)
open ServicePlatformShim (Called)
open ServicePlatformInvoke (Pending)
open ServicePlatformInvokePost renaming post → afterStores
open ServicePlatformSelected (Selected)

variable {initial ram : Bytes} {x : XSt} {B k j : Nat} {lsr gf : Nat → Nat}
  {mode : ServiceModeSwitch.Input} {scratch : St} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr}

open ServicePlatformIntQuota (view)
open Sys.KBootQuota (Held)

/-- The two older reset witnesses locate the serial rows. Only the actual
settled dispatch outputs are passed to resume and DONE. -/
inductive Chain (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (s : Schedule) (last : Batch) (tenant : Tenant)
    (r : Sys.KAdmission.Mem) (n l : Nat) (result : End) : Prop where
  | link {o q out b : Output} {e d a irq : Event} {w v z y yr u zr z₂ y₂ yf vf zf : XSt}
      {t row : S} {m m₂ : Bytes} {f₁ g₁ f₂ g₂ : Nat}
      (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last tenant o)
      (called : Called ram x scratch gf retire p o e w q d v out z) (posted : Pending p x v z y m)
      (first : Delivered ram x v out.user (publish y) (afterStores m) gf a)
      (one : Sent lsr a.ram (ServicePlatformExitGate.handler (publish y) a) t p.a.m false yr u zr r f₁ g₁)
      (selected : Selected v a zr) (resumed : Entered p v zr a scratch b z₂)
      (postedB : ServicePlatformResultTrace.Pending p v zr a z₂ y₂ m₂)
      (second : Gate ram zr a b.user (publish y₂) (postAt .b m₂) gf irq)
      (two : Sent (fun i => lsr (p.a.t.reads+i)) irq.ram (ServicePlatformFinalGate.handler (publish y₂) irq)
        row p.d.m true yf vf zf r f₂ g₂)
      (chargeA : n = count p.a.m f₁ g₁) (chargeB : l = count p.d.m f₂ g₂)
      (firstOut : result.first = atPC t (output zr) (dest false))
      (secondOut : result.second = atPC row (output zf) (dest true))
      (cpu : result.cpu = output zf)

structure Complete (ram : Bytes) (x : XSt) (scratch : St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    (p : ServiceRun.Pair staged B lsr) (j : Nat) (s : Schedule) (last : Batch) (tenant : Tenant)
    (r : Sys.KAdmission.Mem) (n l : Nat) (result : End) (out : S) : Prop where
  chain : Chain ram x scratch gf retire p s last tenant r n l result
  exact : ∀ f i g k, ServicePlatformPaidRun.run ram scratch gf lsr s last tenant f i g k =
    if f = 60 ∧ i = n ∧ g = 62 ∧ k = l then some result else none
  replies : result.replies = (ServiceDma.run (requests last s) ram).2
  exterior : ∀ i, ¬ ServicePlatform.reserved i →
    byte result.cpu i = (ServiceDma.run (requests last s) ram).1 i
  wipe : ∀ tenant i, Sys.KBootPages.privateByte tenant i → byte result.cpu i = 0
  dead : result.cpu.m.mem 0x109000 = 0 ∧ result.cpu.m.mem 0x113000 = 0
  tables : ServicePlatformUserTables.Tables (byte result.cpu)
  closed : ∀ i, Held (view (byte result.cpu)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte result.cpu)) i
  reads : result.first.reads = p.a.t.reads ∧ result.second.reads = p.d.t.reads
  report : ServicePlatformDone.Report p j result out

theorem first (h : ServicePlatform.Handoff initial ram)
    (st : Started ram mode scratch gf retire p x k) (uart : Within B lsr)
    (io : ServicePlatformConsole.Console p j)
    (s : Schedule) (last : Batch) (tenant : Tenant) (len : s.length = k+49) (r : Sys.KAdmission.Mem) :
    ∃ n l result out, Complete ram x scratch gf retire p j s last tenant r n l result out := by
  obtain ⟨o,e,w,q,d,v,res,z,y,m,_,_,entry,c,pa,g,fire,_,same⟩ :=
    ServicePlatformExitDma.first h st s last tenant len
  obtain ⟨t,n,yr,_,left⟩ := ServicePlatformExitTail.finish g p uart
  have aRun := left.report.run
  rw [g.serial] at aRun
  have costA : n = p.a.m := ServicePlatformFinalClock.compare p uart g.sample aRun left.report.pc
  subst n
  obtain ⟨u,zr,fa,ga,one,keep⟩ := ServicePlatformPaidSend.first h st entry c pa g left r
  have selected := ServicePlatformPaidSelect.selectPeer g one
  obtain ⟨b,z₂,y₂,m₂,called,pending,gate,next⟩ := ServicePlatformPaidMiddle.middle h c pa g selected
  obtain ⟨row,l,yf,_,right⟩ := ServicePlatformFinalTail.finish gate p uart
  have bRun := right.report.run
  rw [gate.serial] at bRun
  have costB : l = p.d.m := ServicePlatformFinalClock.compareB p uart gate.sample bRun right.report.pc
  subst l
  obtain ⟨vf,zf,fb,gb,two⟩ := ServicePlatformPaidSend.second h g selected keep called pending gate right r
  let replies := (ServiceDma.run (requests last s) ram).2
  obtain ⟨out,report⟩ := ServicePlatformPaidDone.banner p uart io left right two
    (ServicePlatformPaidFinal.text h gate two) replies
  have cleared := ServicePlatformPaidFinal.both gate two
  have closed := ServicePlatformSettleRows.closed two gate.safe (ServicePlatformSettleRows.paid one).1
  refine ⟨count p.a.m fa ga,count p.d.m fb gb,
    ⟨atPC t (output zr) (dest false),atPC row (output zf) (dest true),output zf,replies⟩,out,?_,
    ServicePlatformPaidExact.exact (fun f =>
      (ServicePlatformVoluntaryDma.fixed h st s last tenant f).trans (fire f))
      one left.matchesReads next two,rfl,
    ServicePlatformPaidExterior.device gate two same,cleared.1,cleared.2,
    ServicePlatformPaidFinal.tables gate two,closed,⟨left.matchesReads,right.matchesReads⟩,report⟩
  exact .link entry c pa g one selected called pending gate two rfl rfl rfl rfl rfl

#print axioms first
end FormLang.Architecture.ServicePlatformPaid
