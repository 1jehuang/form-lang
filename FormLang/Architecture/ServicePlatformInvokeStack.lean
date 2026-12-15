import FormLang.Architecture.ServicePlatformShimData
import FormLang.Architecture.ServicePlatformShimStack
import FormLang.Backend.X64GuestWrapperLow

namespace FormLang.Architecture.ServicePlatformInvokeStack
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables
open Guest.Low.Wrapper (stackPA pageVA)
open ServicePlatformUserTextWalk (private_walk postAt)

variable {m : Bytes} {x : X86.MSt} {v : Nat}
  (h : Tables m) (rootEq : x.cr3 = root .a * 4096) (user : x.cpl = 3) (pk : x.pkru = 0)
  (lo : 0x204fc8 ≤ v) (hi : v < 0x205000) (al : v % 8 = 0)

include h rootEq user pk lo hi al

/-- Fresh POP or RET read, including the caller's return slot. -/
theorem read (fixed : postAt m .a 4 = m) :
    ServicePlatformShimData.load x v m = some (word m (stackPA .a v), m) := by
  have walk := private_walk .a 4 v (.inr rfl) (by omega) hi (h .a)
  have ok : X86.allowed x false true true 0 = true := by simp [X86.allowed, user, pk]
  have offset : v % 4096 = v - pageVA := by unfold pageVA; omega
  simp [ServicePlatformShimData.load, guard, user, al, rootEq, walk, ok, fixed, stackPA, offset]

/-- Fresh PUSH store when the walk's accessed and dirty marks are already set. -/
theorem write (fixed : ServicePlatformShimStack.tagged m .a = m) (r : Nat) :
    ServicePlatformShimStack.push x v r m = some (ServicePlatformFirstWrites.put m (stackPA .a v) r) := by
  have walk := private_walk .a 4 v (.inr rfl) (by omega) hi (h .a)
  have ok : X86.allowed x true true true 0 = true := by simp [X86.allowed, user, pk]
  have offset : v % 4096 = v - pageVA := by unfold pageVA; omega
  unfold ServicePlatformShimStack.tagged at fixed
  simp [ServicePlatformShimStack.push, guard, user, al, rootEq, walk, ok, stackPA, offset, fixed]

end FormLang.Architecture.ServicePlatformInvokeStack
