import FormLang.Architecture.ServicePlatformSettleDispatch
import FormLang.Architecture.ServicePlatformSettleFootprint

namespace FormLang.Architecture.ServicePlatformSettleOutside
open Backend.X64
open ServicePlatformSettleABI (slot)
open ServicePlatformSettleDispatch (Sent)
open ServicePlatformExitReset (output)
open ServicePlatformInitBytes (byte readback)

theorem off {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g)
    (a : Nat) (stack : a < slot i - 48 ∨ BootWrapped.stack i + 8 ≤ a)
    (cur : a ≠ 0x4001e0) (unch : Quota.Low.Unchanged i a)
    (dead : a ≠ BootPair.token i) (dst : a ≠ 0x101130) :
    (output z).m.mem a = y.m.mem a := by
  obtain ⟨_,_,_,p,_⟩ := s.settled.calls
  have order : slot i ≤ BootWrapped.stack i := by cases i <;> decide
  exact (s.frame a (by omega) dead dst).trans
    (ServicePlatformSettleFootprint.off p a (by omega) cur unch)

private theorem outside {lsr m x t j i y v z r f g} (s : Sent lsr m x t j i y v z r f g)
    (a : Nat) (body : a < 8 * Scrub.Low.first (ServiceHandoff.jobId i) ∨ BootPair.token i + 8 ≤ a)
    (stack : a < slot i - 48 ∨ BootPair.token i + 16384 ≤ a)
    (result : a < 0x101130 ∨ 0x101138 ≤ a) (cur : a < 0x4001e0 ∨ 0x4001e8 ≤ a)
    (row : a < 8 * (Sys.KBootQuota.addr i + 1) ∨ 8 * (Sys.KBootQuota.addr i + 4) ≤ a) :
    byte (output z) a = m a := by
  apply readback
  have reset := s.settled.trace.reset
  have data : 8 * Scrub.Low.first (ServiceHandoff.jobId i) + 8192 = BootPair.token i := by
    cases i <;> decide
  have top : BootWrapped.stack i + 8 ≤ BootPair.token i + 16384 := by cases i <;> decide
  have token : BootPair.token i % 8 = 0 := by cases i <;> decide
  have sp : slot i ≤ BootWrapped.stack i := by cases i <;> decide
  refine (off s _ ?_ ?_ ?_ ?_ ?_).trans
    ((reset.effect.frame _ ?_ ?_).trans ((reset.ready.rest _ ?_).trans (congrFun reset.mem _)))
  · clear body result cur row; omega
  · clear body stack result row; omega
  · intro k hk le; clear body stack result cur; omega
  · clear stack result cur row; omega
  · clear body stack cur row; omega
  · clear body result cur row
    unfold Scrub.Low.outside
    unfold ServicePlatformSettleABI.slot at *
    omega
  · intro k hk; clear stack result cur row; omega
  · clear body result cur row
    have low : slot i - 48 ≤ BootSerialAccess.word i 2 := by cases i <;> decide
    have high : BootInterrupt.frame i + 120 ≤ BootPair.token i + 16384 := by cases i <;> decide
    unfold BootExitToReset.Outside
    omega

theorem byteA {lsr m x t j y v z r f g} (s : Sent lsr m x t j false y v z r f g)
    (j' : Nat) (body : j' < 0x107000 ∨ 0x109008 ≤ j') (stack : j' < 0x10cf08 ∨ 0x10d000 ≤ j')
    (result : j' < 0x101130 ∨ 0x101138 ≤ j') (cur : j' < 0x4001e0 ∨ 0x4001e8 ≤ j')
    (row : j' < 0x600208 ∨ 0x600220 ≤ j') : byte (output z) j' = m j' :=
  outside s j' body stack result cur row

theorem byteB {lsr m x t j y v z r f g} (s : Sent lsr m x t j true y v z r f g)
    (j' : Nat) (body : j' < 0x111000 ∨ 0x113008 ≤ j') (stack : j' < 0x116f08 ∨ 0x117000 ≤ j')
    (result : j' < 0x101130 ∨ 0x101138 ≤ j') (cur : j' < 0x4001e0 ∨ 0x4001e8 ≤ j')
    (row : j' < 0x600240 ∨ 0x600258 ≤ j') : byte (output z) j' = m j' :=
  outside s j' body stack result cur row

#print axioms off
#print axioms byteA
#print axioms byteB
end FormLang.Architecture.ServicePlatformSettleOutside
