import FormLang.Architecture.ServicePlatformSwitchWindow

namespace FormLang.Architecture.ServicePlatformSwitchMap
open ServicePlatformStepRead ServicePlatformSwitchWindow

-- Fresh walks under t only, not hardware fetch order or store interleaving.
theorem before {t m code out}
    (ok : ServicePlatformFirstResume.pull t 0x100337 15 m ServicePlatformFirstSplit.before = some (code, out)) :
    ∃ n p, gather t 0x100337 m 8 = some (ServicePlatformFirstSplit.before.data.toList.take 8, n) ∧
      gather t 0x10033f n 4 = some ((ServicePlatformFirstSplit.before.data.toList.drop 8).take 4, p) ∧
      gather t 0x100343 p 3 = some (ServicePlatformFirstSplit.before.data.toList.drop 12, out) := by
  obtain ⟨n, first, rest⟩ := ServicePlatformSwitchWindow.split (a := 8) (b := 7) (pull ok).2
  obtain ⟨p, second, last⟩ := ServicePlatformSwitchWindow.split (a := 4) (b := 3) rest
  rw [List.drop_drop] at last
  exact ⟨n, p, first, second, last⟩

theorem after {t m code out}
    (ok : ServicePlatformFirstResume.pull t 0x100346 22 m ServicePlatformFirstSplit.after = some (code, out)) :
    ∃ n p, gather t 0x100346 m 7 = some (ServicePlatformFirstSplit.after.data.toList.take 7, n) ∧
      gather t 0x10034d n 8 = some ((ServicePlatformFirstSplit.after.data.toList.drop 7).take 8, p) ∧
      gather t 0x100355 p 7 = some (ServicePlatformFirstSplit.after.data.toList.drop 15, out) := by
  obtain ⟨n, first, rest⟩ := ServicePlatformSwitchWindow.split (a := 7) (b := 15) (pull ok).2
  obtain ⟨p, second, last⟩ := ServicePlatformSwitchWindow.split (a := 8) (b := 7) rest
  rw [List.drop_drop] at last
  exact ⟨n, p, first, second, last⟩

end FormLang.Architecture.ServicePlatformSwitchMap
