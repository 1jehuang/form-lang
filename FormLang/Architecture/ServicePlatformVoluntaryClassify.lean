import FormLang.Architecture.ServicePlatformResetStep

namespace FormLang.Architecture.ServicePlatformVoluntaryClassify
open Backend.X64 ServicePlatformResetStep
open ServicePlatformFrontSave (flags)
open ServicePlatformFrontStep (cmp)

def args (x : XSt) : XSt :=
  flags (((x.set 7 (x.r 3)).set 6 (x.m.mem (x.r 3 + 16))).set 2 0) false true

theorem classify {m} {x : XSt} (txt : ServicePlatformYieldText.Text m)
    (v : x.m.mem (x.r RSP + 120) = 128) :
    Path m ⟨x, 0x100295, 0, []⟩ ⟨args x, 0x1002b7, 0, []⟩ 5 := by
  obtain ⟨job, peer, zero, yieldCmp, je, _⟩ := ServicePlatformResetDecode.classify txt
  refine .step job (.step peer (.step zero (.step yieldCmp ?_)))
  change Path m ⟨cmp (args x) (x.m.mem (x.r RSP + 120)) 128, 0x1002a7, 0, []⟩ _ 1
  rw [v]
  exact .step je (.refl _)

theorem keep {m} {x : XSt} (txt : ServicePlatformYieldText.Text m)
    (ne : x.r 2 % 2^64 ≠ 0) :
    Path m ⟨x, 0x1002fd, 0, []⟩ ⟨flags x false false, 0x100310, 0, []⟩ 2 := by
  obtain ⟨test, jne, _⟩ := ServicePlatformResetDecode.service txt
  refine .step test ?_
  change Path m ⟨flags x false (decide (x.r 2 % 2^64 = 0)), 0x100300, 0, []⟩ _ 1
  rw [decide_eq_false ne]
  exact .step jne (.refl _)

#print axioms classify
#print axioms keep
end FormLang.Architecture.ServicePlatformVoluntaryClassify
