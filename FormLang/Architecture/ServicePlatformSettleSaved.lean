import FormLang.Architecture.ServicePlatformSettleDispatch

namespace FormLang.Architecture.ServicePlatformSettleSaved
open Backend.X64 BootByteWalk
open BootInterrupt (frame)
open ServicePlatformExitGate (Delivered handler)
open ServicePlatformExitReset (output)
open ServicePlatformSettleDispatch (Sent)
open ServicePlatformSettleABI (slot)

variable {lsr ram x w u s m gf a t j y v z r f g}
    (d : Delivered ram x w u s m gf a)
    (one : Sent lsr a.ram (handler s a) t j false y v z r f g)
include d one

theorem saved (k : Nat) (lt : k < 22) :
    (output z).m.mem (frame true + 8*k) =
      word (ServicePlatformInitBytes.byte w) (frame true + 8*k) := by
  obtain ⟨_,_,_,p,_⟩ := one.settled.calls
  have reset := one.settled.trace.reset
  have sep : BootWrapped.stack false + 8 ≤ frame true ∧ BootPair.token false < frame true ∧
      0x101130 < frame true ∧ slot false + 8 ≤ frame true ∧ frame true + 8*22 ≤ 0x400000 ∧
      frame false + 120 ≤ frame true ∧ Scrub.Low.stack (ServiceHandoff.jobId false) ≤ frame true ∧
      8*(Scrub.Low.first (ServiceHandoff.jobId false) + 1024) ≤ frame true := by decide
  let addr := frame true + 8*k
  refine (one.frame addr (.inr (by omega)) (by omega) (by omega)).trans ?_
  refine (ServicePlatformSettleFrame.kept one.settled.trace p addr (by omega) (.inr (by omega))).trans ?_
  refine (reset.effect.frame addr (.inr (by omega)) (by intro n hn; omega)).trans ?_
  refine (reset.ready.rest addr (.inr (by omega))).trans ?_
  exact (congrFun reset.mem addr).trans (d.safe.saved k lt)

theorem root : (output z).m.cr3 = 0x103000 := by
  have reset := one.settled.trace.reset
  rw [one.root, reset.effect.stable.cr3, reset.ready.stable.cr3, ← d.sample.incoming.cr3, d.mem]
  change word a.ram 0x109008 = _
  exact (ServicePlatformYieldState.agree fun j _ _ =>
    ServicePlatformExitSample.off d.live d.normal j (by omega)).trans d.live.record

#print axioms saved
#print axioms root
end FormLang.Architecture.ServicePlatformSettleSaved
