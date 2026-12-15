import FormLang.Architecture.ServicePlatformFrontStep
import FormLang.Architecture.ServicePlatformRouteStep
import FormLang.Architecture.ServicePlatformResetRange
import FormLang.Architecture.ServicePlatformExitSerial

namespace FormLang.Architecture.ServicePlatformHandlerRange

theorem front {m pc op len} (h : ServicePlatformFrontDecode.fetch m pc = some (op, len)) :
    0x100239 ≤ pc ∧ pc ≤ 0x100290 := by
  unfold ServicePlatformFrontDecode.fetch at h
  split at h
  · assumption
  contradiction

theorem guardPC {m pc op len} (h : ServicePlatformRouteDecode.fetch m pc = some (op, len)) :
    0x100383 ≤ pc ∧ pc < 0x1003cc := by
  unfold ServicePlatformRouteDecode.fetch at h
  split at h
  · assumption
  contradiction

theorem serial {m pc op len} (h : ServicePlatformExitSerial.code m pc = some (op, len)) :
    (0x1003cc ≤ pc ∧ pc < 0x1003ee) ∨ (0x101010 ≤ pc ∧ pc < 0x101044) := by
  unfold ServicePlatformExitSerial.code BootSerialReturn.window at h
  split at h
  · exact .inl ‹_›
  split at h
  · right; omega
  split at h
  · right; omega
  contradiction

#print axioms front
#print axioms guardPC
#print axioms serial
end FormLang.Architecture.ServicePlatformHandlerRange
