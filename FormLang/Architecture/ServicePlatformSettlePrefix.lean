import FormLang.Architecture.ServicePlatformSettleABI
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServicePlatformSettlePrefix
open Backend.X64 Backend.X64ShippedAccept ServicePlatformInitBytes
open ServicePlatformSettleABI (slot)

variable {i op body x m p t k}

theorem off (d : Quota.Low.Decoded staged i op body) (e : Quota.Low.Entry x m i)
    (sp : x.r RSP = slot i) (path : XSteps (Quota.Low.text body) 0 x p t k)
    (a : Nat) (hi : a < 0x400000) (stack : a < slot i - 48 ∨ slot i ≤ a) :
    t.m.mem a = x.m.mem a := by
  apply ServicePlatformQuotaFrame.prefix_frame d e path a
  · simpa only [Quota.Low.Outside, sp] using stack
  · intro j _ _
    have base : 0x80000 ≤ Sys.KBootQuota.addr i := by cases i <;> decide
    omega

theorem kept (d : Quota.Low.Decoded staged i op body) (e : Quota.Low.Entry x m i)
    (sp : x.r RSP = slot i) (path : XSteps (Quota.Low.text body) 0 x p t k)
    (a : Nat) (lo : 0x117000 ≤ a) (hi : a < 0x118000) : byte t a = byte x a := by
  have top : slot i ≤ 0x117000 := by cases i <;> decide
  unfold byte
  rw [off d e sp path (a - a % 8) (by omega) (.inr (by omega))]

#print axioms off
#print axioms kept

end FormLang.Architecture.ServicePlatformSettlePrefix
