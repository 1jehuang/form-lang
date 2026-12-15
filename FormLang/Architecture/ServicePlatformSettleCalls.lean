import FormLang.Architecture.ServicePlatformSettleStep

namespace FormLang.Architecture.ServicePlatformSettleCalls
open ServicePlatformSettleStep Backend.X64 ServicePlatformSettleABI
open BootSerialReturn (S)
open ServicePlatformSettleDecode (left right)

variable {m : BootByteWalk.Bytes}

theorem finish (txt : ServicePlatformYieldText.Text m) (i : Bool) (t : S) (x : XSt) :
    Path m (atPC t x (block i)) (atPC t (issue i (choose i x) (finishPC i)) (finishTarget i)) 5 := by
  cases i
  · obtain ⟨a,b,c,d,e,_⟩ := left txt
    exact .step a (.step b (.step c (.step d (.step e (.refl _)))))
  · obtain ⟨a,b,c,d,e,_⟩ := right txt
    exact .step a (.step b (.step c (.step d (.step e (.refl _)))))

theorem stale (txt : ServicePlatformYieldText.Text m) (i : Bool) (t : S) (x : XSt) :
    Path m (atPC t x (second i))
      (atPC t (issue i x (stalePC i)) (ServicePlatformInitCode.reserveTarget i)) 4 := by
  cases i
  · obtain ⟨a,b,c,d,_⟩ := (left txt).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact .step a (.step b (.step c (.step d (.refl _))))
  · obtain ⟨a,b,c,d,_⟩ := (right txt).2.2.2.2.2.2.2.2.2.2.2.2.2
    exact .step a (.step b (.step c (.step d (.refl _))))

#print axioms finish
#print axioms stale
end FormLang.Architecture.ServicePlatformSettleCalls
