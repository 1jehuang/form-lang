import FormLang.Architecture.ServicePlatformSwitchDecode

namespace FormLang.Architecture.ServicePlatformSwitchWidths

theorem width {bs : List UInt8} {op : ServicePlatformSwitchDecode.Op} {n : Nat} {tail : List UInt8}
    (h : ServicePlatformSwitchDecode.decode bs = some (op, n, tail)) :
    0 < n ∧ n ≤ 8 ∧ n + tail.length = bs.length ∧ bs.drop n = tail := by
  unfold ServicePlatformSwitchDecode.decode at h
  split at h <;> try contradiction
  all_goals
    try
      change (if _ then some _ else none) = _ at h
      split at h <;> try contradiction
    cases h
    exact ⟨by decide, by decide, Nat.add_comm _ _, rfl⟩

end FormLang.Architecture.ServicePlatformSwitchWidths
