import FormLang.Architecture.ServicePlatformInvokeStep
import FormLang.Architecture.ServicePlatformShimRet

namespace FormLang.Architecture.ServicePlatformInvokeLeave
open Backend.X64 Guest.Low.Wrapper ServicePlatformInvokeStep

theorem pc : Guest.Fetch.rip exitPC = 0x2001c1 := by rfl

theorem ret {x m} {t : Sys.KBootPages.Tenant} (live : Live x m t) (h : Guest.RetAccess.Return t x) :
    leave (Guest.Fetch.rip exitPC) x m = some (0x200039, exec1 .ret x, m) ∧
      Live (exec1 .ret x) m t := by
  have fetched : fetch (Guest.Fetch.rip exitPC) x m = some (.ret, 1, m) :=
    live.fetch terminal
  have load := ServicePlatformInvokeStack.read_at t (v := 0x204ff8) live.tables live.root
    live.cpl live.pk (by decide) (by decide) (by decide) live.marks.stack
  have saved : BootByteWalk.word m (stackPA t 0x204ff8) = 0x200039 :=
    (live.words _ (by cases t <;> decide)).trans h.word
  rw [saved] at load
  constructor
  · simp [leave, fetched, h.rsp, load]
  · exact ⟨live.tables, live.marks, live.text, live.root, live.cpl, live.pk, live.hit, live.words⟩

#print axioms pc
#print axioms ret
end FormLang.Architecture.ServicePlatformInvokeLeave
