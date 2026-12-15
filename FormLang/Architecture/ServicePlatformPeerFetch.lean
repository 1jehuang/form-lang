import FormLang.Architecture.ServicePlatformUserFetch

namespace FormLang.Architecture.ServicePlatformPeerFetch
open Backend.X64 BootByteWalk Sys.KBootPages ServicePlatformUserTables ServicePlatformUserFetch
open ServicePlatformUserTextWalk renaming post → textPost

theorem off (m : Bytes) (t : Tenant) (a : Nat)
    (outside : a < root t * 4096 ∨ root t * 4096 + 16384 ≤ a) : textPost m t a = m a := by
  simp only [textPost,access,mark,ite_eq_right (show a ≠ root t * 4096 + 12288 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 8192 + 8 by omega),
    ite_eq_right (show a ≠ root t * 4096 + 4096 by omega),ite_eq_right (show a ≠ root t * 4096 by omega)]

#print axioms off
end FormLang.Architecture.ServicePlatformPeerFetch
