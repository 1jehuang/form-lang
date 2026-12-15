import FormLang.Architecture.ServicePlatformSerialExtend

namespace FormLang.Architecture.ServicePlatformSerialPacket
open ServicePlatformQueue BootSerialReturn

/-- Successful runs with different poll budgets need agree only through the first run. -/
theorem same {lsr other B C j k bs}
    (left : cursor lsr B 0 bs = some j) (right : cursor other C 0 bs = some k)
    (agree : ∀ i, i < j → (thre (lsr i) ↔ thre (other i))) : j = k :=
  same_ready (fun _ => Iff.rfl) (move left fun i _ => agree i) right

#print axioms same
end FormLang.Architecture.ServicePlatformSerialPacket
