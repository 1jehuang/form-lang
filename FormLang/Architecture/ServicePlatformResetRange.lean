import FormLang.Architecture.ServicePlatformResetDecode

namespace FormLang.Architecture.ServicePlatformResetRange
open ServicePlatformResetDecode

theorem valid {m pc op n} (h : fetch m pc = some (op, n)) :
    (0x100295 ≤ pc ∧ pc < 0x100310) ∨ (0x10050b ≤ pc ∧ pc < 0x100521) := by
  unfold fetch at h
  split at h
  · exact .inl ‹_›
  split at h
  · exact .inr ‹_›
  contradiction

set_option maxRecDepth 4096 in
/-- The interrupt text already contains this comparison before the reset arm at 0x100295. -/
theorem earlyCmp {m} (txt : ServicePlatformYieldText.Text m) :
    decode (((ServiceLoader.block m 0x100223 237).drop (0x100282-0x100223)).map UInt8.toNat) =
      some (.cmp 32, 6) ∧ fetch m 0x100282 = none := by
  simp (config := { decide := true }) only [fetch, txt.interrupt, ↓reduceIte]

#print axioms valid
#print axioms earlyCmp
end FormLang.Architecture.ServicePlatformResetRange
