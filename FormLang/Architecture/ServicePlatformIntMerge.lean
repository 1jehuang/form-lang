import FormLang.Architecture.ServicePlatformDmaFirst
import FormLang.Architecture.ServicePlatformIntFrame

namespace FormLang.Architecture.ServicePlatformIntMerge
open ServicePlatformDma ServicePlatformIntFrame

/-- Only the pushed fields must agree. Exterior bytes still come from traffic. -/
theorem saved_merge {u v : Sys.X86Trap.St}
    (a : ServiceStart.Initial false u) (ta : 8*u.rsp0 = 0x10d000)
    (b : ServiceStart.Initial false v) (tb : 8*v.rsp0 = 0x10d000)
    (m n : BootByteWalk.Bytes) : saved (merge m n) u = merge (saved m v) n := by
  funext j
  by_cases h : ServicePlatform.reserved j
  · rw [inside _ _ _ h]
    simp only [saved, stub, hardware, ServiceStart.afterInt, ta, tb,
      a.pc, b.pc, a.cs, b.cs, a.flags, b.flags, a.sp, b.sp, a.ss, b.ss,
      ServicePlatformFirstWrites.put, inside _ _ _ h]
  · rw [outside _ _ _ h, off _ ta j (by unfold ServicePlatform.reserved at h; omega),
      outside _ _ _ h]

end FormLang.Architecture.ServicePlatformIntMerge
