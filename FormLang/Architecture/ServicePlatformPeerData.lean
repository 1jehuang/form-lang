import FormLang.Architecture.ServicePlatformYield

namespace FormLang.Architecture.ServicePlatformPeerData

/-- GDT, peer frame and shared shim bytes preserved from handoff. -/
def Kept (m ram : BootByteWalk.Bytes) : Prop :=
  ∀ a, (0x101070 ≤ a ∧ a < 0x1010b0) ∨ (0x113000 ≤ a ∧ a < 0x117000) ∨
    (0x200000 ≤ a ∧ a < 0x200050) → m a = ram a

end FormLang.Architecture.ServicePlatformPeerData
