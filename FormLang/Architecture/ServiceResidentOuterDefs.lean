import FormLang.Architecture.ServiceResidentDmaRun
import FormLang.Architecture.ServicePilotLiveDecode

namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)

/-- A controller transition leaves all exterior words alone, on both sides of the resident image. -/
def Keeps (x y : XSt) : Prop := ∀ a, ¬ reserved a → y.m.mem a = x.m.mem a

variable {x y z : XSt}

theorem Keeps.refl (x : XSt) : Keeps x x := fun _ _ => rfl

theorem Keeps.trans (a : Keeps x y) (b : Keeps y z) : Keeps x z :=
  fun i h => (b i h).trans (a i h)

theorem Keeps.bytes (h : Keeps x y) :
    Hardware.ServiceDma.AgreeOutside reserved (bytes y) (bytes x) := by
  intro a off
  unfold ServicePilotLiveDecode.bytes Backend.X64.Scrub.Low.byte
  rw [h _ (by unfold Backend.X64.cell reserved; unfold reserved at off; omega)]

#print axioms Keeps.refl
#print axioms Keeps.trans
#print axioms Keeps.bytes

end FormLang.Architecture.ServiceResidentWitnessElf.Outer
