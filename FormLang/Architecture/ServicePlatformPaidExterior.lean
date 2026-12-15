import FormLang.Architecture.ServicePlatformPaidRun
import FormLang.Architecture.ServicePlatformSettleOutside

namespace FormLang.Architecture.ServicePlatformPaidExterior
open ServicePlatformInitBytes (byte)
open ServicePlatformExitReset (output)
open ServicePlatformSettleDispatch (Sent)

variable {lsr ram zr a u s m gf e t j y v z r f g}
  (d : ServicePlatformFinalGate.Gate ram zr a u s m gf e)
  (two : Sent lsr e.ram (ServicePlatformFinalGate.handler s e) t j true y v z r f g)

include d two

theorem outside (i : Nat) (ext : ¬ServicePlatform.reserved i) :
    byte (output z) i = a.ram i := by
  refine (ServicePlatformSettleOutside.byteB two i ?_ ?_ ?_ ?_ ?_).trans (d.safe.exterior i ext) <;>
    unfold ServicePlatform.reserved at ext <;> omega

theorem device {dev old : BootByteWalk.Bytes} (same : a.ram = ServicePlatformDma.merge old dev)
    (i : Nat) (ext : ¬ServicePlatform.reserved i) : byte (output z) i = dev i := by
  rw [outside d two i ext, same]
  exact ServicePlatformDma.outside old dev i ext

#print axioms outside
#print axioms device
end FormLang.Architecture.ServicePlatformPaidExterior
