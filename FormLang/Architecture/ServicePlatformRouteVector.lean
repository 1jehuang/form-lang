import FormLang.Architecture.ServicePlatformRouteStep

namespace FormLang.Architecture.ServicePlatformRouteVector
open Backend.X64 ServicePlatformRouteStep

/-- Vector 129 falls through both vector guards and loads the job pointer into RSI. -/
theorem vector {m : BootByteWalk.Bytes} (txt : ServicePlatformYieldText.Text m) (y : XSt)
    (vec : y.m.mem (y.r 4 + 128) = 129) :
    Path m ⟨y,0x100383,0,[]⟩
      ⟨{y.set 6 (y.m.mem (y.r 3 + 24)) with cf := false, zf := true},0x1003a3,0,[]⟩ 5 := by
  obtain ⟨cmp128, je, cmp129, jne, load, _⟩ := ServicePlatformRouteDecode.sites txt
  refine .step cmp128 ?_
  simp only [act, vec]
  refine .step je ?_
  change Path m ⟨{y with cf := false, zf := false},0x100391,0,[]⟩ _ 3
  refine .step cmp129 ?_
  have vec' : y.m.mem (({y with cf := false, zf := false} : XSt).r 4 + 128) = 129 := vec
  simp only [act, vec']
  refine .step jne ?_
  change Path m ⟨{y with cf := false, zf := true},0x10039f,0,[]⟩ _ 1
  exact .step load (.refl _)

#print axioms vector
end FormLang.Architecture.ServicePlatformRouteVector
