import FormLang.Architecture.ServicePlatformInvokeStep
import FormLang.Architecture.ServicePlatformShimRet

namespace FormLang.Architecture.ServicePlatformInvokeLeave
open Backend.X64 Guest.Low.Wrapper ServicePlatformInvokeStep

theorem pc : Guest.Fetch.rip exitPC = 0x2001c1 := by rfl

theorem ret {x m} (live : Live x m) (h : Guest.RetAccess.Return .a x) :
    leave (Guest.Fetch.rip exitPC) x m = some (0x200039, exec1 .ret x, m) ∧
      Live (exec1 .ret x) m := by
  have fetched : fetch (Guest.Fetch.rip exitPC) x m = some (.ret, 1, m) :=
    live.fetch terminal
  have load := ServicePlatformInvokeStack.read (v := 0x204ff8) live.tables live.root
    live.cpl live.pk (by decide) (by decide) (by decide) live.marks.stack
  have saved : BootByteWalk.word m (stackPA .a 0x204ff8) = 0x200039 :=
    (live.words _ (by decide)).trans h.word
  rw [saved] at load
  constructor
  · simp [leave, fetched, h.rsp, load]
  · exact ⟨live.tables, live.marks, live.text, live.root, live.cpl, live.pk, live.hit, live.words⟩

#print axioms pc
#print axioms ret
end FormLang.Architecture.ServicePlatformInvokeLeave
