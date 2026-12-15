import FormLang.Architecture.ServicePlatformRouteBounds
import FormLang.Architecture.ServicePlatformRouteVector
import FormLang.Architecture.ServicePlatformRouteFlags
import FormLang.Architecture.ServicePlatformRouteLink
import FormLang.Architecture.ServicePlatformFront
import FormLang.Architecture.ServicePlatformReset

/-! Join the live CALL operands to the row without seeding its pointer or
    restoring pre-guard flags. Both paths end at the original row return. -/
namespace FormLang.Architecture.ServicePlatformRoute
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open BootSerialReturn (S)
open ServicePlatformRouteStep (Path)
open ServicePlatformFront (called)
open ServicePlatformExitReport (Report sourceAt)
open ServicePlatformRouteFlags (flags)

variable {m : Bytes} {x : XSt} {i : Bool} {B n : Nat} {lsr : Nat → Nat} {t : S}

def row (i : Bool) (x : XSt) :=
  ServicePlatformFrontRax.set (flags (sourceAt i x) false false) x.m.cr3

structure Routed (lsr : Nat → Nat) (m : Bytes) (x : XSt) (t : S) (n : Nat) (i : Bool) : Prop where
  front : ServicePlatformFrontStep.Path m (ServicePlatformFrontStep.start x) (called x) 28
  path : Path m (called x) (row i x) 11
  entered : ServicePlatformRouteStep.handler m x = some (row i x)
  run : BootSerialReturn.Run lsr (ServicePlatformExitSerial.code m) (row i x) t n
  reset : ServicePlatformResetStep.Path m t (ServicePlatformReset.target t) 15

private theorem sameFlags (v : S) (n : Nat) :
    flags (ServicePlatformFrontRax.set (flags v false false) n) false false =
      ServicePlatformFrontRax.set (flags v false false) n := rfl

private theorem guardPath (txt : ServicePlatformYieldText.Text m)
    (h : ServicePlatformExitSample.Sample x i) : Path m (called x) (row i x) 11 := by
  have w := ServicePlatformFrontFields.words h
  have start := ServicePlatformFrontFields.source h
  have startEq := congrArg (fun v => flags v false false) start
  rw [sameFlags] at startEq
  unfold called row
  rw [← startEq]
  generalize ServicePlatformFrontFields.cpu x = y at w ⊢
  obtain ⟨vec,ok,v⟩ := w
  have p := ServicePlatformRouteVector.vector txt y vec
  have val : y.m.mem (y.m.mem (y.r 3 + 24) + 8) % 2^64 ≤ 255 := by
    rw [v]; cases i <;> decide
  let z := {y.set 6 (y.m.mem (y.r 3 + 24)) with cf := false, zf := true}
  have q := ServicePlatformRouteBounds.bounds txt z ok val
  exact p.trans q

theorem route (h : ServicePlatformExitSample.Sample x i)
    (txt : ServicePlatformYieldText.Text m)
    (link : ServicePlatformExitSerial.code m = BootSerialReturn.code staged)
    (code : ServiceLoader.block m 0x10050b 22 = BootSerialAccess.span staged 0x150b 22)
    (r : Report lsr B m x t n i) : Routed lsr m x t n i := by
  have g := guardPath txt h
  have f := ServicePlatformFront.path txt h.incoming (.inl h.vector)
  have entry := ServicePlatformFrontStep.entered f rfl
  have first := ServicePlatformRouteFlags.run link rfl r.run r.pc false false
  refine ⟨f,g,?_,ServicePlatformFrontRax.run link rfl first r.pc _,
    ServicePlatformReset.path h txt code r⟩
  rw [ServicePlatformRouteStep.handler,entry]
  simp only [Option.bind_eq_bind,Option.bind_some]
  exact ServicePlatformRouteStep.guarded g rfl

#print axioms route
end FormLang.Architecture.ServicePlatformRoute
