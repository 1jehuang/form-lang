import FormLang.Architecture.ServicePlatformSerial
import FormLang.Architecture.ServicePlatformSettleDecision
import FormLang.Architecture.ServicePlatformSettleBytes
import FormLang.Architecture.ServicePlatformSettlePeer

/-! The two computed guards and their actual rows in a finite execution.
    Keep the prior reporting subtotal comparable by adding the guards separately. -/
namespace FormLang.Architecture.ServicePlatformRouteCharge
open Backend.X64 BootByteWalk Hardware
open BootSerialReturn (S)
open Sys.KBootPages (Tenant)
open Sys.X86Trap (St)
open ServicePlatformDma (Schedule Batch)
open ServicePlatformFinalRun (End)
open ServicePlatformTerminalRun (run)
open ServicePlatformRoute (Routed)

variable {initial ram : Bytes} {x : XSt} {lsr gf : Nat → Nat} {scratch : St}
  {s : Schedule} {last : Batch} {t : Tenant} {b : ByteArray} {regs : Sys.KAdmission.Mem}
  {u : S} {rs : List ServiceDma.Reply} {k f n g l i : Nat}

private theorem move {m x t j a} (r : Routed lsr m x t j a) {other : Nat → Nat}
    (same : ∀ q, q < t.reads → other q = lsr q) : Routed other m x t j a :=
  ⟨r.front,r.path,r.entered,ServicePlatformSerialRow.transfer r.run same,r.reset⟩

/-- One result, two guard traces and the DONE trace. The second serial run starts
    where the first actually stopped reading, even if all future polls stall. -/
theorem handlers (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ∃ (r : End), ∃ m a p d y z,
      ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r ∧
      ServicePlatformSettleStart.Trace lsr m a r.first n false y ∧
      ServicePlatformSettleStart.Trace (fun q => lsr (r.first.reads + q)) p d r.second l true z ∧
      ServicePlatformSettleDecision.Text ram (ServicePlatformInitABI.back y) ∧
      ServicePlatformSettleDecision.Text ram (ServicePlatformInitABI.back z) ∧
      (∀ rs, ServicePlatformFinalAccounts.Closed r.first y (ServicePlatformExitReport.entry r.second) z rs) ∧
      ServicePlatformDoneStep.Path lsr (ServicePlatformDoneLive.start r) u i := by
  obtain ⟨good,same,p,y,j,r,start,d,_,_,rfl,rfl,rfl,rfl,rfl⟩ :=
    ServicePlatformSerialSafety.recover h ServiceModeSwitch.witness ServiceResume.silent ok
  have endRun := d.prior.exact 60 p.a.m 62 p.d.m
  rw [ite_eq_left (And.intro rfl ⟨rfl,rfl,rfl⟩)] at endRun
  have agree : ∀ q, q < u.reads → lsr q = good q := fun q hq => (same q hq).symm
  obtain ⟨e,c⟩ := ServicePlatformSerialTransfer.cut endRun d.out.trace agree
  have bound : r.first.reads + r.second.reads ≤ u.reads :=
    (ServicePlatformSerialSuffix.bounds c).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,entry,ca,pa,ga,a,cb,pb,gb,b,_⟩ := d.prior.chain
  have cert := Backend.X64StagedPolicy.staged_certificate
    Backend.X64ShippedPaired.staged_paired Backend.X64ShippedAccept.staged_receipt
  have wa := Guest.Low.Wrapper.survivor (ServiceCertificate.inputs cert .a)
    ca.entry pa.trace.outcome.run.path
  have wb := Guest.Low.Wrapper.survivor (ServiceCertificate.inputs cert .b)
    cb.entry pb.outcome.run.path
  have fa := (ServicePlatformExitLedger.paid ga.safe ga.fits ga.mem a.report.ready).1
  have fb := (ServicePlatformFinalLedger.paid gb.safe gb.mem b.report.ready).1
  have ra : Routed lsr _ _ _ _ false := move a.routed (fun q lt => agree q (by omega))
  have rb : Routed (fun q => lsr (r.first.reads + q)) _ _ _ _ true :=
    move b.routed (fun q lt => (agree _ (by omega)).trans
      (congrArg (fun j => good (j+q)) a.matchesReads))
  have left := ServicePlatformSettleStart.trace ra (ServicePlatformExitCuts.inputA ga a) ga.text ga.sample
      (ServicePlatformSettleWarm.warm false _) (ServicePlatformSettleEvent.words ga.normal wa)
      fa (a.retired.paid false)
  have right := ServicePlatformSettleStart.trace rb (ServicePlatformFinalTail.input gb b) gb.text gb.sample
      (ServicePlatformSettleWarm.warm true _) (ServicePlatformSettleEvent.words gb.normal wb)
      fb b.retired.paid
  have first := ServicePlatformSettleBytes.kept h start ca pa entry.restore
    (ts := ServicePlatformDma.roots s) (fun _ hj => ServicePlatformDma.inside _ _ _ hj) ga
  have second := ServicePlatformSettlePeer.kept ga a pb gb
  exact ⟨r,_,_,_,_,_,_,e,left,right,ServicePlatformSettleCode.text h left first,
    ServicePlatformSettleCode.text h right (fun j lo hi => (second j lo hi).trans (first j lo hi)),
    fun regs => b.close a regs,c⟩

theorem paths (h : ServicePlatform.Handoff initial ram)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    ∃ (r : End), ∃ m a p d,
      ServicePlatformFinalRun.run ram scratch gf lsr s last t f n g l = some r ∧
      Routed lsr m a r.first n false ∧
      Routed (fun q => lsr (r.first.reads + q)) p d r.second l true ∧
      ServicePlatformDoneStep.Path lsr (ServicePlatformDoneLive.start r) u i := by
  obtain ⟨r,_,_,_,_,_,_,e,a,b,_,_,_,c⟩ := handlers h ok
  exact ⟨r,_,_,_,_,e,a.route,b.route,c⟩

def subtotal (k n l i : Nat) := ServicePlatformFinal.total k n l + i + 2*11

theorem price (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    subtotal k n l i = k + 24482 + 3*u.reads ∧
    k + 24839 ≤ subtotal k n l i ∧ subtotal k n l i ≤ 25311 + 3*u.reads := by
  have safe := ServicePlatformSerialSafety.safe h launch ok
  have limit := launch.bound
  have low := (ServicePlatformSerialCharge.lower safe.costs).2.2.2
  rw [subtotal,safe.subtotal]
  omega

/-- Include both complete non-timer entries, starting at CLD. -/
def throughCall (k n l i : Nat) := subtotal k n l i + 2*28

theorem charged (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    throughCall k n l i = k + 24538 + 3*u.reads ∧
    k + 24895 ≤ throughCall k n l i ∧ throughCall k n l i ≤ 25367 + 3*u.reads := by
  have p := price h launch ok
  unfold throughCall
  omega

/-- Add both return classifiers and nested CALL setups. The reset bodies
    and their RETs are already in the original subtotal. -/
def throughSetup (k n l i : Nat) := throughCall k n l i + 2*15

theorem setup (h : ServicePlatform.Handoff initial ram) (launch : ServicePlatformLaunch.Run ram b regs x k)
    (ok : run ram scratch gf lsr s last t f n g l i = some (u,rs)) :
    throughSetup k n l i = k + 24568 + 3*u.reads ∧
    k + 24925 ≤ throughSetup k n l i ∧ throughSetup k n l i ≤ 25397 + 3*u.reads := by
  have p := charged h launch ok
  unfold throughSetup
  omega

#print axioms setup
#print axioms charged
#print axioms handlers
#print axioms paths
#print axioms price
end FormLang.Architecture.ServicePlatformRouteCharge
