import FormLang.Architecture.ServicePlatformInitPrefix

namespace FormLang.Architecture.ServicePlatformStepWindow

/-- Only the consumed prefix needs to fit inside the known block. -/
theorem split {m : BootByteWalk.Bytes} {base pc len width n : Nat}
    (lo : base ≤ pc) (le : n ≤ width) (fits : pc + n ≤ base + len) :
    ∃ tail, ServiceLoader.block m pc width =
      ((ServiceLoader.block m base len).drop (pc - base)).take n ++ tail := by
  refine ⟨(ServiceLoader.block m pc width).drop n, ?_⟩
  have hprefix : (ServiceLoader.block m pc width).take n =
      ((ServiceLoader.block m base len).drop (pc - base)).take n := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, ServiceLoader.block, List.length_ofFn]
      omega
    · intro j _ _
      simp only [List.getElem_take, List.getElem_drop, ServiceLoader.block, List.getElem_ofFn]
      congr 1
      omega
  rw [← hprefix, List.take_append_drop]

/-- Transfer a tail-independent decode to the current instruction fetch. -/
theorem decode {ram t} {pc : Nat} {α : Type} (live : ServicePlatformInitPrefix.Intact ram t)
    (lo : 0x10040d ≤ pc) (n : Nat) (le : n ≤ 15) (fits : pc + n ≤ 0x10050b)
    (d : List UInt8 → α) (result : α)
    (atPC : ∀ tail, d (((ServicePlatformInitCode.caller.data.toList.drop (pc - 0x10040d)).take n)
      ++ tail) = result) :
    d (ServiceLoader.block (ServicePlatformInitBytes.byte t) pc 15) = result := by
  obtain ⟨tail, h⟩ := split (m := ServicePlatformInitBytes.byte t) (len := 254) lo le fits
  rw [h, live.wrapper]
  exact atPC tail

end FormLang.Architecture.ServicePlatformStepWindow
