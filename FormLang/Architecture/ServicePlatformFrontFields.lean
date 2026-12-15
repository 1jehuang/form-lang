import FormLang.Architecture.ServicePlatformFrontStep
import FormLang.Architecture.ServicePlatformFrontRax
import FormLang.Architecture.ServicePlatformRouteSample

namespace FormLang.Architecture.ServicePlatformFrontFields
open Backend.X64

def cpu (x : XSt) :=
  ServicePlatformFrontSave.flags ((ServicePlatformRouteSample.called x).set 0 x.m.cr3) false false

theorem words {x i} (h : ServicePlatformExitSample.Sample x i) :
    let y := cpu x
    let p := y.m.mem (y.r 3 + 24)
    y.m.mem (y.r RSP + 128) = 129 ∧ y.m.mem p % 2^64 = 1 ∧
    y.m.mem (p+8) % 2^64 = (if i then 255 else 42) := by
  have w := ServicePlatformRouteSample.words h
  unfold cpu
  generalize ServicePlatformRouteSample.called x = z at w ⊢
  simp only [ServicePlatformFrontSave.flags, XSt.set, XSt.r,
    show ∀ f a, X86.upd f 0 a 3 = f 3 from fun _ _ => rfl,
    show ∀ f a, X86.upd f 0 a RSP = f RSP from fun _ _ => rfl] at w ⊢
  exact ⟨w.1, w.2.2.2⟩

private theorem swap (z : XSt) (v : Nat) :
    let y := ServicePlatformFrontSave.flags (z.set 0 v) false false
    BootSerialReturn.S.mk (y.set 6 (y.m.mem (y.r 3+24))) 0x1003cc 0 [] =
      ServicePlatformFrontRax.set (ServicePlatformRouteFlags.flags
        ⟨z.set 6 (z.m.mem (z.r 3+24)), 0x1003cc, 0, []⟩ false false) v := by
  have commute (f : Nat → Nat) (a b : Nat) :
      X86.upd (X86.upd f 0 a) 6 b = X86.upd (X86.upd f 6 b) 0 a := by
    funext j
    by_cases hj : j = 0 <;> simp [X86.upd, hj]
  simp only [ServicePlatformFrontSave.flags, ServicePlatformFrontRax.set,
    ServicePlatformRouteFlags.flags, XSt.set, XSt.r, commute,
    show ∀ f a, X86.upd f 0 a 3 = f 3 from fun _ _ => rfl]

theorem source {x i} (h : ServicePlatformExitSample.Sample x i) :
    let y := cpu x
    BootSerialReturn.S.mk (y.set 6 (y.m.mem (y.r 3+24))) 0x1003cc 0 [] =
      ServicePlatformFrontRax.set
        (ServicePlatformRouteFlags.flags (ServicePlatformExitReport.sourceAt i x) false false) x.m.cr3 := by
  unfold cpu
  rw [← ServicePlatformRouteSample.source h]
  exact swap (ServicePlatformRouteSample.called x) x.m.cr3

#print axioms words
#print axioms source
end FormLang.Architecture.ServicePlatformFrontFields
