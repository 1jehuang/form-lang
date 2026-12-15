import FormLang.Architecture.ServicePlatformInvoke
import FormLang.Architecture.ServicePlatformIntFrame

namespace FormLang.Architecture.ServicePlatformExitSafe
open Backend.X64 BootByteWalk
open ServiceLoaderTrace (QuotaKey)
open ServicePlatformInvokeTrace (ProtectedState)
open ServicePlatformIntFrame (exited exit_off_at)

/-- A's exit delivery may overwrite A's frame. Only B's saved frame is retained. -/
structure Safe (x v : XSt) (m : Bytes) : Prop where
  quota : ∀ a, QuotaKey a → a%8 = 0 → word m a = x.m.mem a
  held : ∀ i, Sys.KBootQuota.Held (ServicePlatformIntQuota.view m) i 1 false
  peer : ∀ a, Sys.KBootPages.privateByte .b a → m a = ServicePlatformShim.memory v a
  ra : word m 0x108ff8 = 0x200039
  saved : ∀ j, j < 22 → word m (BootInterrupt.frame true + 8*j) =
    word (ServicePlatformInitBytes.byte v) (BootInterrupt.frame true + 8*j)

theorem safe {x v : XSt} {m : Bytes} {u : Sys.X86Trap.St}
    (p : ProtectedState x v m) (top : 8*u.rsp0 = 0x10d000) : Safe x v (exited m u) := by
  have off (a : Nat) (h : a < 0x109000 ∨ 0x10d000 ≤ a) : exited m u a = m a := by
    apply exit_off_at false m top
    exact h.imp_left fun lt => Nat.lt_of_lt_of_le lt (by decide)
  have kept (a : Nat) (key : QuotaKey a) : word (exited m u) a = word m a := by
    apply ServicePlatformYieldState.agree
    intro j lo hi
    unfold QuotaKey at key
    exact off j (by omega)
  refine ⟨fun a key ha => (kept a key).trans (p.quota a key ha),
    fun i => (p.held i).move ⟨?_,?_⟩, ?_, ?_, ?_⟩
  · exact kept (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide)
  · intro k hk
    apply kept
    right; right; right
    cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
      show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega
  · intro a ha
    have lower : 0x10d000 ≤ (Sys.KBootPages.root .b + 4)*4096 := by decide
    exact (off a (.inr (Nat.le_trans lower ha.1))).trans (p.peer a ha)
  · refine Eq.trans ?_ p.ra
    apply ServicePlatformYieldState.agree
    exact fun a _ hi => off a (.inl hi)
  · intro j hj
    refine Eq.trans ?_ (p.saved true j hj)
    apply ServicePlatformYieldState.agree
    have lower : 0x10d000 ≤ BootInterrupt.frame true := by decide
    exact fun a lo _ => off a (.inr (by omega))

#print axioms safe
end FormLang.Architecture.ServicePlatformExitSafe
