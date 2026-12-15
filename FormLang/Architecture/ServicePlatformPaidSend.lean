import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformSettleBytes
import FormLang.Architecture.ServicePlatformSettlePeer

/-! Dispatch the live quota calls on each original interrupt image. The two calls on B
    fetch their bytes through the actual settled A output, not a fresh handoff. -/
namespace FormLang.Architecture.ServicePlatformPaidSend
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

theorem first {s last tenant o e w q d v out z y m a t n yr old}
    (h : ServicePlatform.Handoff initial ram) (st : Started ram mode scratch gf retire p x k)
    (entry : ServicePlatformDma.Entry ram x scratch gf retire p s last tenant o)
    (ca : Called ram x scratch gf retire p o e w q d v out z)
    (pa : Pending p x v z y m)
    (ga : Delivered ram x v out.user (publish y) (afterStores m) gf a)
    (row : ServicePlatformExitTail.Done p x v (publish y) a t n yr old)
    (r : Sys.KAdmission.Mem) :
    ∃ u zr f g, Sent lsr a.ram (ServicePlatformExitGate.handler (publish y) a) t n false yr u zr r f g ∧
      ∀ i, 0x117000 ≤ i → i < 0x117c39 → a.ram i = ram i := by
  have cert := Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired Backend.X64ShippedAccept.staged_receipt
  have wa := Guest.Low.Wrapper.survivor (ServiceCertificate.inputs cert .a)
    ca.entry pa.trace.outcome.run.path
  have fa := (ServicePlatformExitLedger.paid ga.safe ga.fits ga.mem row.report.ready).1
  have left := ServicePlatformSettleStart.trace row.routed (ServicePlatformExitCuts.inputA ga row)
    ga.text ga.sample (ServicePlatformSettleWarm.warm false _)
    (ServicePlatformSettleEvent.words ga.normal wa) fa (row.retired.paid false)
  have code := ServicePlatformSettleBytes.kept h st ca pa entry.restore
    (ts := ServicePlatformDma.roots s) (fun _ hj => ServicePlatformDma.inside _ _ _ hj) ga
  obtain ⟨u,f,g,proof⟩ := ServicePlatformSettle.settle h left (ServicePlatformSettleCode.text h left code) r
  obtain ⟨zr,sent⟩ := ServicePlatformSettleDispatch.send proof ga.slot
  exact ⟨u,zr,f,g,sent,code⟩

theorem second {v u s m a zr b z y w e t n yf old}
    (h : ServicePlatform.Handoff initial ram) (ga : Delivered ram x v u s m gf a)
    (selected : Selected v a zr)
    (code : ∀ i, 0x117000 ≤ i → i < 0x117c39 → a.ram i = ram i)
    (cb : Entered p v zr a scratch b z) (pb : ServicePlatformResultTrace.Pending p v zr a z y w)
    (gb : Gate ram zr a b.user (publish y) (postAt .b w) gf e)
    (row : ServicePlatformFinalTail.Done p zr a (publish y) e t n yf old)
    (r : Sys.KAdmission.Mem) :
    ∃ vf zf f g, Sent (fun q => lsr (p.a.t.reads+q)) e.ram
      (ServicePlatformFinalGate.handler (publish y) e) t n true yf vf zf r f g := by
  have cert := Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired Backend.X64ShippedAccept.staged_receipt
  have wb := Guest.Low.Wrapper.survivor (ServiceCertificate.inputs cert .b)
    cb.entry pb.outcome.run.path
  have fb := (ServicePlatformFinalLedger.paid gb.safe gb.mem row.report.ready).1
  have right := ServicePlatformSettleStart.trace row.routed (ServicePlatformFinalTail.input gb row)
    gb.text gb.sample (ServicePlatformSettleWarm.warm true _)
    (ServicePlatformSettleEvent.words gb.normal wb) fb row.retired.paid
  have kept := ServicePlatformSettlePeer.kept_at ga selected pb gb
  have text := ServicePlatformSettleCode.text h right (fun i lo hi => (kept i lo hi).trans (code i lo hi))
  obtain ⟨vf,f,g,proof⟩ := ServicePlatformSettle.settle h right text r
  obtain ⟨zf,sent⟩ := ServicePlatformSettleDispatch.send proof gb.safe.dead
  exact ⟨vf,zf,f,g,sent⟩

#print axioms first
#print axioms second
end FormLang.Architecture.ServicePlatformPaidSend
