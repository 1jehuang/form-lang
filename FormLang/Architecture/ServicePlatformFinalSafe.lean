import FormLang.Architecture.ServicePlatformResultKeep

namespace FormLang.Architecture.ServicePlatformFinalSafe
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte)
open ServicePlatformIntFrame (exited exit_off_at)

/-- B's delivery may overwrite its own saved frame. -/
structure Safe (zr : XSt) (a : ServicePlatformIntRun.Event) (m : Bytes) : Prop where
  held : Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) true 1 false
  wiped : ∀ j, Sys.KBootPages.privateByte .a j → m j = 0
  ledger : ∀ j, QuotaKey j → word m j = word (byte (output zr)) j
  exterior : ∀ j, ¬ ServicePlatform.reserved j → m j = a.ram j
  ra : word m 0x112ff8 = 0x200039
  dead : word m 0x109000 = 0

theorem safe {v zr : XSt} {a : ServicePlatformIntRun.Event} {m : Bytes} {u : Sys.X86Trap.St}
    (p : ServicePlatformResultKeep.State v zr a m) (top : 8*u.rsp0 = 0x117000)
    (dead : word m 0x109000 = 0) : Safe zr a (exited m u) := by
  have off (a : Nat) (h : a < 0x113000 ∨ 0x117000 ≤ a) : exited m u a = m a := by
    apply exit_off_at true m top
    exact h.imp_left fun lt => Nat.lt_of_lt_of_le lt (by decide)
  have kept (a : Nat) (key : QuotaKey a) : word (exited m u) a = word m a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    unfold QuotaKey at key
    exact off j (by omega)
  refine ⟨p.held.move ⟨?_,?_⟩, ?_, fun j key => (kept j key).trans (p.ledger j key), ?_, ?_, ?_⟩
  · exact kept (8*Sys.KBootQuota.saved true) (by unfold QuotaKey; decide)
  · intro k hk
    apply kept
    right; right; right
    simp only [show Sys.KBootQuota.addr true = 0xc0047 from rfl]; omega
  · intro j hj
    refine (off j ?_).trans (p.wiped j hj)
    simp only [Sys.KBootPages.privateByte, Sys.KBootPages.root] at hj
    omega
  · intro j outside
    refine (off j ?_).trans (p.exterior j outside)
    unfold ServicePlatform.reserved at outside
    omega
  · refine Eq.trans ?_ p.ra
    apply ServicePlatformYieldState.agree
    exact fun j _ hi => off j (.inl hi)
  · refine Eq.trans ?_ dead
    apply ServicePlatformYieldState.agree
    exact fun j _ hi => off j (.inl (by omega))

#print axioms safe
end FormLang.Architecture.ServicePlatformFinalSafe
