import FormLang.Architecture.ServicePlatformRouteBounds
import FormLang.Architecture.ServicePlatformRouteVector
import FormLang.Architecture.ServicePlatformRouteFlags
import FormLang.Architecture.ServicePlatformRouteLink

/-! Join the live CALL operands to the row without seeding its pointer or
    restoring pre-guard flags. Both paths end at the original row return. -/
namespace FormLang.Architecture.ServicePlatformRoute
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S)
open ServicePlatformRouteStep (Path beginAt enter)
open ServicePlatformExitReport (Report sourceAt)
open ServicePlatformRouteFlags (flags)

variable {m : Bytes} {x : XSt} {i : Bool} {B n : Nat} {lsr : Nat → Nat} {t : S}

def row (i : Bool) (x : XSt) := flags (sourceAt i x) false false

structure Routed (lsr : Nat → Nat) (m : Bytes) (x : XSt) (t : S) (n : Nat) (i : Bool) : Prop where
  path : Path m (beginAt x) (row i x) 11
  entered : enter m x = some (row i x)
  run : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (row i x) t n

private theorem guardPath (txt : ServicePlatformYieldText.Text m)
    (h : ServicePlatformExitSample.Sample x i) : Path m (beginAt x) (row i x) 11 := by
  have w := ServicePlatformRouteSample.words h
  have start := ServicePlatformRouteSample.source h
  unfold row beginAt
  rw [← start]
  generalize ServicePlatformRouteSample.called x = y at w ⊢
  obtain ⟨vec,_,_,ok,v⟩ := w
  have p := ServicePlatformRouteVector.vector txt y vec
  have val : y.m.mem (y.m.mem (y.r 3 + 24) + 8) % 2^64 ≤ 255 := by
    rw [v]; cases i <;> decide
  let z := {y.set 6 (y.m.mem (y.r 3 + 24)) with cf := false, zf := true}
  have q := ServicePlatformRouteBounds.bounds txt z ok val
  exact p.trans q

theorem route (h : ServicePlatformExitSample.Sample x i)
    (txt : ServicePlatformYieldText.Text m)
    (link : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (r : Report lsr B m x t n i) : Routed lsr m x t n i := by
  have g := guardPath txt h
  exact ⟨g, ServicePlatformRouteStep.entered g rfl,
    ServicePlatformRouteFlags.run link rfl r.run r.pc false false⟩

#print axioms route
end FormLang.Architecture.ServicePlatformRoute
