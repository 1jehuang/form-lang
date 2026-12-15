import FormLang.Architecture.ServicePlatformIntFrame
import FormLang.Architecture.ServicePlatformFirst
import FormLang.Architecture.ServicePlatformIntMarks

namespace FormLang.Architecture.ServicePlatformIntQuota
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open Sys.KBootPages (Tenant)
open ServicePlatformFirstResume ServicePlatformFirstEntry ServicePlatformInitBytes
open ServicePlatformStepMarks ServicePlatformRun
open ServiceLoaderTrace (QuotaKey)

def view (m : Bytes) (j : Nat) := word m (8*j)

private theorem recover {x : XSt} {m : Bytes} {a : Nat} (aligned : a % 8 = 0)
    (small : x.m.mem a < 2^64) (eq : ∀ j, a ≤ j → j < a+8 → m j = byte x j) :
    word m a = x.m.mem a := by
  let w := ServicePlatformFirstWrites.put m a (x.m.mem a)
  have part (p n : Nat) (lo : a ≤ p) (hi : p+n ≤ a+8) : readLE m p n = readLE w p n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      have base : p - p%8 = a := by omega
      have e : m p = w p := by
        rw [eq p lo (by omega)]
        apply ServicePlatformInitBytes.readback
        rw [base, ServicePlatformFirstWrites.readback, Nat.mod_eq_of_lt small]
      rw [readLE, readLE.eq_2 w p n, e, ih _ (by omega) (by omega)]
  exact (part a 8 (Nat.le_refl _) (Nat.le_refl _)).trans ((ServicePlatformFirstWrites.readback _ _ _).trans
    (Nat.mod_eq_of_lt small))

variable {initial ram b : Bytes} {x : XSt} {mode : ServiceModeSwitch.Input}
  {scratch : Sys.X86Trap.St} {gf lsr : Nat → Nat} {retire : BootInterrupt.Hook}
  {B k : Nat} {p : ServiceRun.Pair staged B lsr} {ts : List Tenant} {t : Tenant} {o : Output}

/-- Reserved input agreement suffices, even if other bytes changed before first entry. -/
theorem held (h : ServicePlatform.Handoff initial ram)
    (start : Started ram mode scratch gf retire p x k) (len : ts.length = k+49)
    (r : Returned t x b scratch o)
    (same : ∀ a, ServicePlatform.reserved a → b a =
      ServicePlatformUserSeed.backing ram (marks ts (byte x)) a) :
    let n := ServicePlatformIntFrame.saved (ServicePlatformFirst.afterFetch o.ram) o.user
    (∀ a, QuotaKey a → a%8=0 → word n a = x.m.mem a) ∧
    ∀ i, Sys.KBootQuota.Held (view n) i 1 false := by
  intro n
  have launch := start.launch ram gf
  have agree := ((start.connected h).1.finish ts len).2.1
  have small (a : Nat) (key : QuotaKey a) (ha : a%8=0) : x.m.mem a < 2^64 := by
    have paid (i : Bool) : x.m.mem (8*Sys.KBootQuota.saved i) = 2 := (launch.held i).1
    rcases key with rfl | rfl | rfl | range
    · rw [show x.m.mem 0x101000 = 2 from paid false]; decide
    · rw [show x.m.mem 0x101008 = 2 from paid true]; decide
    · exact launch.fits _ (.inl rfl)
    · rw [show a = 8*(a/8) by omega]
      exact launch.fits (a/8) (.inr (by omega))
  have words (a : Nat) (key : QuotaKey a) (ha : a%8=0) : word n a = x.m.mem a := by
    apply recover ha (small a key ha)
    intro j lo hi
    have area : (0x101000 ≤ j ∧ j < 0x101010) ∨ (0x400000 ≤ j ∧ j < 0x800000) := by
      unfold QuotaKey at key
      omega
    have outside : ServicePlatformStepMemory.Outside j := by
      intro u l hl
      have bounds : 0x103000 ≤ Sys.KBootPages.root u * 4096 ∧
          Sys.KBootPages.root u * 4096 ≤ 0x10d000 := by cases u <;> decide
      omega
    have fetch (m : Bytes) : ServicePlatformUserTextWalk.post m .a j = m j := by
      rcases area with low | high
      · exact ServicePlatformIntMarks.low m j (by omega)
      · exact ServicePlatformUserTextWalk.text m .a j (by omega)
    unfold n
    rw [ServicePlatformIntFrame.off _ r.top _ (by omega), ServicePlatformFirst.afterFetch,
      fetch, fetch, r.bytes, ServicePlatformFirstEffect.frame _ _ _ outside (by omega) (by omega),
      same j (by unfold ServicePlatform.reserved; omega),
      ServicePlatformUserSeed.unchanged _ _ _ (by omega) (by omega) (by omega), agree.outside j outside]
  refine ⟨words,fun i => (launch.held i).move ⟨?_,?_⟩⟩
  · exact words (8*Sys.KBootQuota.saved i) (by cases i <;> unfold QuotaKey <;> decide) (by omega)
  · intro j hj
    apply words
    · right; right; right
      cases i <;> simp only [show Sys.KBootQuota.addr false = 0xc0040 from rfl,
        show Sys.KBootQuota.addr true = 0xc0047 from rfl] <;> omega
    · omega

#print axioms held
end FormLang.Architecture.ServicePlatformIntQuota
