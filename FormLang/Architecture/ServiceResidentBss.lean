import FormLang.Architecture.ServiceResidentImage
import FormLang.Architecture.ServiceResidentPagesLoad

namespace FormLang.Architecture.ServiceResidentImage
open BootByteWalk (Bytes readLE)
open ServicePilotLoadedRun (load installed)

/-- The BSS ends just after the last packed slot, before the controller
load. Neither the controller nor the guest load overwrites these bytes. -/
theorem bss {b : ByteArray} (ok : check b) (ram : Bytes)
    (a n : Nat) (lo : 0x117000 ≤ a) (hi : a+n ≤ 0x11d1f0) :
    readLE (load b ram) a n = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    obtain ⟨pages,layout,_⟩ := parts ok
    simp only [ServiceResidentImage.layout,decide_eq_true_eq] at layout
    have clear : load b ram a = 0 := by
      simp only [load,(ServiceResidentPages.decoded pages).1,List.foldl_cons,List.foldl_nil,installed]
      rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),ite_eq_right (by omega)]
    rw [readLE,clear,ih _ (by omega) (by omega)]
    rfl

#print axioms bss
end FormLang.Architecture.ServiceResidentImage
