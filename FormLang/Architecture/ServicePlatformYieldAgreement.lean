import FormLang.Architecture.ServicePlatformYieldDispatch
import FormLang.Architecture.ServicePlatformYieldMatch

namespace FormLang.Architecture.ServicePlatformYieldAgreement
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootCallSite
open Sys.X86Trap (St)
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)
open ServicePlatformInitBytes (byte)
open ServiceLoaderTrace (QuotaKey)

structure Compared (w z : XSt) : Prop where
  selected : w.r 0 = (reload service z).r 0
  pc : nextPC service z = 0x100337
  slot : word (byte w) 0x109000 = (reload service z).m.mem 0x109000
  frame : ∀ j, j < 22 → word (byte w) (0x10cf50+8*j) = (reload service z).m.mem (0x10cf50+8*j)
  ledger : ∀ a, QuotaKey a → a%8 = 0 → word (byte w) a = (reload service z).m.mem a

/-- Compare against the dispatcher that feeds the witnessed continuation. -/
def Agrees {B lsr} (p : ServiceRun.Pair staged B lsr) (code : ByteArray) (x : XSt) (scratch : St)
    (gf : Nat → Nat) (retire : BootInterrupt.Hook) (o : Output) (e : Event) (w : XSt) :=
  ∃ irq handled dispatched v x' y' z' w' r,
    BootIDT.invoke code 128 true (ServiceExitGate.supervisor (BootExitContext.kernel staged false) x)
      false (ServiceStart.afterInt o.user) gf = some irq ∧
    ServicePlatformIntObserve.Match (e.kernel o.cpu) irq ∧
    ServiceLoaderTrace.Yield staged false x o.user gf retire irq handled dispatched code ∧
    ServiceLoaderTrace.Continuation p scratch gf retire code dispatched v x' y' z' w' r ∧
    Compared w dispatched

theorem agree {ram x scratch gf retire B lsr o e w} {p : ServiceRun.Pair staged B lsr}
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e)
    (r : ServicePlatformYieldDispatch.Dispatched o e w) (pad : Bytes) :
    Agrees p (ServicePlatformSnapshot.image ram pad) x scratch gf retire o e w := by
  obtain ⟨irq,y,z,v,x',y',z',w',t,inv,m,s,tail⟩ := d.agree pad
  refine ⟨irq,y,z,v,x',y',z',w',t,inv,m,s,tail,?_⟩
  refine ⟨r.selected.trans s.selected.symm, s.branch, ?_, ?_, ?_⟩
  · exact (r.aligned _ rfl).trans (r.image.slot.trans s.published.symm)
  · intro j hj
    exact (r.aligned _ (by omega)).trans
      (ServicePlatformYieldMatch.frame s m r.image.pushed r.fields j hj)
  · intro a key al
    exact ((ServicePlatformYieldPaid.paid d r.outside).1 a key al).trans (s.quota a key).symm

#print axioms agree
end FormLang.Architecture.ServicePlatformYieldAgreement
