import FormLang.Architecture.ServicePlatformExitWarm
import FormLang.Backend.X64StackLow

namespace FormLang.Architecture.ServicePlatformSettleWarm
open Backend.X64 Backend.X64ShippedAccept Backend.X64ShippedPaired

private theorem projected (k x : XSt) {a w} (h : Dispatch.Low.Hit (BootExitSetup.cached k).m a w) :
    let y := {k with m := {k.m with reg := x.m.reg, mem := x.m.mem}, df := x.df, cf := x.cf, zf := x.zf}
    Dispatch.Low.Hit (BootExitSetup.cached y).m a w := h

theorem hit (i : Bool) (x : XSt) {a : Nat} (lo : a < X86.KBASE) (w : Bool) :
    Dispatch.Low.Hit (ServicePlatformExitWarm.irqAt i x).m a w :=
  projected (BootExitContext.kernel staged i) x (BootExitSetup.warm_hit staged i lo w)

def All (x : XSt) := ∀ a, a < X86.KBASE → ∀ w, Dispatch.Low.Hit x.m a w

theorem warm (i : Bool) (x : XSt) : All (ServicePlatformExitWarm.irqAt i x) :=
  fun _ lo w => hit i x lo w

theorem All.move {x y} (h : All x) (p : Dispatch.Low.Stable x y) : All y :=
  fun a lo w => p.hit (h a lo w)

theorem All.word {x} (h : All x) (a : Nat) (lo : a + 7 < X86.KBASE) (w : Bool)
    (d : Nat) (hd : d < 8) :
    X86.xlate x.m (a + d) w = (some (a + d), x.m.tlb, 0, x.m.mem) :=
  Dispatch.Low.translate (h (a + d) (by omega) w)

end FormLang.Architecture.ServicePlatformSettleWarm
