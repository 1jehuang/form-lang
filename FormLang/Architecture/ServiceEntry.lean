import FormLang.Architecture.BootSecondEntry

/-! Loaded input words and immutable job fields for both jobs at the return to A, with B still runnable. -/
namespace FormLang.Architecture.ServiceEntry
open Backend.X64 Guest BootPair ServiceHandoff BootCacheWalk
structure Ready (b : ByteArray) (m : Nat → Nat) : Prop where
  data : ∀ (i : Bool) j, j < 259 → m (Placement.dataPA (jobId i)+8*j) = byteImageMem b (Placement.dataPA (jobId i)+8*j)
  record : ∀ (i : Bool) d, d ∈ [8,16,24,32] → m (token i+d) = byteImageMem b (token i+d)
  live : m (8*slot true) = token true
end FormLang.Architecture.ServiceEntry
