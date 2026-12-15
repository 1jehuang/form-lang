import FormLang.Architecture.ServicePlatformRoute
import FormLang.Architecture.ServicePlatformFinalClock

/-! Recover chronological port order from the live row at the pair's clock. -/
namespace FormLang.Architecture.ServicePlatformPortRouted
open Backend.X64 Backend.X64ShippedAccept BootByteWalk BootSerialReturn
open ServicePlatformExitReport (sourceAt report_at)
open ServicePlatformPortOrder (Ordered)

private theorem sameEnd {lsr c s t u n} (a : BootSerialReturn.Run lsr c s t n)
    (b : BootSerialReturn.Run lsr c s u n) : t = u := by
  induction a generalizing u with
  | refl => cases b; rfl
  | step h _ ih =>
    cases b with
    | step g rest =>
      rw [h] at g
      cases g
      exact ih rest

variable {B : Nat} {lsr : Nat → Nat} {m : Bytes} {x : XSt} {t : S}

private theorem routed {i : Bool} {k : Nat} (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x i)
    (link : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (r : ServicePlatformRoute.Routed lsr m x t k i)
    (clock : ∀ {z : S} {n}, BootSerialReturn.Run lsr (BootSerialReturn.code staged)
      (sourceAt i x) z n → z.pc = BootSerialAccess.outer.ra → n = k) :
    Ordered lsr t.reads t.log := by
  obtain ⟨z,n,q⟩ := report_at i a link w
  have serial := q.run
  rw [link] at serial
  have count := clock serial q.pc
  have flags := ServicePlatformRouteFlags.run link rfl q.run q.pc false false
  have live := ServicePlatformFrontRax.run link rfl flags q.pc x.m.cr3
  rw [count] at live
  rw [sameEnd r.run live]
  exact ServicePortLog.ordered staged_receipt a.incoming a.metadata serial q.pc

theorem first (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x false)
    (link : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (r : ServicePlatformRoute.Routed lsr m x t p.a.m false) : Ordered lsr t.reads t.log :=
  routed w a link r (fun run pc => ServicePlatformFinalClock.compare p w a run pc)

theorem second (p : ServiceRun.Pair staged B lsr) (w : Within B lsr)
    (a : ServicePlatformExitSample.Sample x true)
    (link : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (r : ServicePlatformRoute.Routed (fun j => lsr (p.a.t.reads+j)) m x t p.d.m true) :
    Ordered (fun j => lsr (p.a.t.reads+j)) t.reads t.log := by
  have shifted : Within B (fun j => lsr (p.a.t.reads+j)) := by
    intro j
    simpa only [Nat.add_assoc] using w (p.a.t.reads+j)
  exact routed shifted a link r (fun run pc => ServicePlatformFinalClock.compareB p w a run pc)

#print axioms first
#print axioms second
end FormLang.Architecture.ServicePlatformPortRouted
