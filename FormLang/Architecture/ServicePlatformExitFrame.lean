import FormLang.Architecture.ServicePlatformExitTail

namespace FormLang.Architecture.ServicePlatformExitFrame
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitTail (Done)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte readback)

variable {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}

theorem off (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z)
    (j : Nat) (body : j < 0x107000 ∨ 0x109008 ≤ j)
    (stack : j < 0x10cf08 ∨ 0x10d000 ≤ j) (result : j < 0x101130 ∨ 0x101138 ≤ j) :
    byte (output z) j = a.ram j := by
  apply readback
  refine (o.retired.outside _ (by omega) (by omega) (by omega)).trans ?_
  refine (o.retired.effect.frame _ ?_ ?_).trans ((o.report.ready.rest _ ?_).trans (congrFun d.mem _))
  · change j - j % 8 < 0x10cf08 ∨ 0x10cf38 ≤ j - j % 8
    omega
  · intro i hi
    rw [show Scrub.Low.first .a = 0x107000 / 8 by decide]
    omega
  · have low : 0x10cf08 ≤ BootSerialAccess.word false 2 := by decide
    have high : BootInterrupt.frame false + 120 ≤ 0x10d000 := by decide
    unfold BootExitToReset.Outside
    omega

theorem root (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    (output z).m.cr3 = 0x103000 := by
  rw [o.retired.root, o.retired.effect.stable.cr3, o.report.ready.stable.cr3,
    ← d.sample.incoming.cr3, d.mem]
  change word a.ram 0x109008 = _
  exact (ServicePlatformYieldState.agree fun j _ _ =>
    ServicePlatformExitSample.off d.live d.normal j (by omega)).trans d.live.record

theorem tables (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    ServicePlatformUserTables.Tables (byte (output z)) := by
  intro tenant l hl i hi
  have same : word (byte (output z)) ((Sys.KBootPages.root tenant + l)*4096 + 8*i) =
      word m ((Sys.KBootPages.root tenant + l)*4096 + 8*i) := by
    apply ServicePlatformYieldState.agree
    intro j lo high
    have range : Sys.KBootPages.root tenant = 259 ∨ Sys.KBootPages.root tenant = 269 := by
      cases tenant <;> decide
    exact (off d o j (by omega) (by omega) (by omega)).trans
      (ServicePlatformExitSample.off d.live d.normal j (by omega))
  rw [same]
  exact d.live.tables tenant l hl i hi

#print axioms off
#print axioms root
#print axioms tables
end FormLang.Architecture.ServicePlatformExitFrame
