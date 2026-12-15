import FormLang.Architecture.ServicePlatformSettle
import FormLang.Architecture.ServicePlatformSettleDispatchLedger

namespace FormLang.Architecture.ServicePlatformSettleReadback
open Backend.X64
open BootByteWalk (Bytes word)
open ServicePlatformInitReset (ledger)
open ServicePlatformInitABI (back)
open ServicePlatformInitBytes (byte word_eq)
open ServicePlatformIntQuota (view)
open ServicePlatformSettleOuter (result)
open ServicePlatformSettleReload (args)
open ServicePlatformSettleDispatchLedger (Frame rows)
open Sys.KBootQuota (Held Same saved addr)

variable {lsr : Nat → Nat} {m : Bytes} {x y v w : XSt} {t : BootSerialReturn.S}
  {j f g : Nat} {i : Bool} {r : Sys.KAdmission.Mem}

theorem paid (d : ServicePlatformSettle.Settled lsr m x t j i y v r f g)
    (fr : Frame i (args (result i v)) w) :
    Held (view (byte w)) i 1 true ∧ BootQuotaChain.NoReplay (view (byte w)) i ∧
    Same (!i) (ledger (back y)) (view (byte w)) := by
  obtain ⟨live,_,peer⟩ := d.ledger_ok
  obtain ⟨_,_,a,p,_⟩ := d.calls
  have read (q : Nat) (small : ledger w q < 2^64) : view (byte w) q = ledger w q :=
    ServicePlatformYieldStore.read (z := w) (p := 8*q) (by omega) small
  have row (b : Bool) (k : Nat) (hk : k ≤ 6) :
      view (byte w) (addr b + k) = ledger (args (result i v)) (addr b + k) := by
    have acc : Quota.Low.Account (addr b + k) := by
      right
      have bounds : 0xc0040 ≤ addr b ∧ addr b ≤ 0xc0040 + 7 := by cases b <;> decide
      omega
    have eq := (rows fr b).2 k hk
    refine (read _ ?_).trans eq
    rw [eq, show ledger (args (result i v)) (addr b + k) = a (addr b + k) from
      p.stale.state.view _ acc]
    exact p.stale.state.fits _ acc
  have own := live.move (n := view (byte w)) ⟨(read _ (by
    rw [(rows fr i).1, live.1]; decide)).trans (rows fr i).1, row i⟩
  refine ⟨own, BootQuotaChain.noReplay own, ?_, fun k hk => (row (!i) k hk).trans (peer.2 k hk)⟩
  -- The peer reservation is outside Fits, but came from the IRQ byte image.
  have eq := (rows fr (!i)).1.trans peer.1
  have src : ledger w (saved (!i)) = word m (8 * saved (!i)) := by
    rw [eq, ServicePlatformSettleLedger.kept d.trace.reset _ (by
      cases i <;> unfold ServiceLoaderTrace.QuotaKey <;> decide)]
    exact (d.trace.reset.ready.rest (8 * saved (!i)) (by cases i <;> unfold BootExitToReset.Outside <;> decide)).trans
      (congrFun d.trace.reset.mem _)
  exact (word_eq (t := w) (p := 8 * saved (!i)) (by omega) src).trans (src.symm.trans eq)

#print axioms paid
end FormLang.Architecture.ServicePlatformSettleReadback
