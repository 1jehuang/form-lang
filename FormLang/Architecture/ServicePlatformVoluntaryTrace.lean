import FormLang.Architecture.ServicePlatformFront
import FormLang.Architecture.ServicePlatformRouteStep

namespace FormLang.Architecture.ServicePlatformVoluntaryTrace
open Backend.X64 BootInterrupt ServicePlatformRouteStep ServicePlatformFrontFields

def ready (x : XSt) : XSt := ServicePlatformFrontSave.flags (cpu x) false true
private theorem fields (x : XSt) :
    (cpu x).r 4 = (ServicePlatformRouteSample.called x).r RSP ∧
    (ready x).r RSP = (ServicePlatformRouteSample.called x).r RSP ∧
    (ready x).m.mem = (ServicePlatformRouteSample.called x).m.mem ∧
    (cpu x).m.mem = (ServicePlatformRouteSample.called x).m.mem ∧
    Dispatch.Low.Stable (ServicePlatformRouteSample.called x) (ready x) := by
  unfold ready cpu
  generalize ServicePlatformRouteSample.called x = z
  exact ⟨rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩⟩


theorem vector {m x i} (txt : ServicePlatformYieldText.Text m) (h : Incoming x i)
    (v : x.m.mem (x.r RSP) = 128) :
    Path m (ServicePlatformFront.called x) ⟨ready x,0x10040c,0,[]⟩ 2 := by
  have vec : (cpu x).m.mem ((cpu x).r 4 + 128) = 128 := by
    rw [(fields x).1, (fields x).2.2.2.1]
    have l : BootTraceSample.Layout x (ServicePlatformRouteSample.called x) i :=
      BootTraceSample.layout h BootSerialAccess.outer.ra
    exact l.vector.trans v
  obtain ⟨cmp, je, _⟩ := ServicePlatformRouteDecode.sites txt
  unfold ServicePlatformFront.called
  refine .step cmp ?_
  simp only [act, vec]
  exact .step je (.refl _)

theorem ret {x i} (h : Incoming x i) :
    Guest.RetAccess.destination (ready x) = some 0x100295 ∧
    (exec1 .ret (ready x)).r RSP = frame i ∧
    (exec1 .ret (ready x)).m.mem = (ready x).m.mem ∧
    (exec1 .ret (ready x)).df = (ready x).df ∧
    ∀ j, j ≠ RSP → (exec1 .ret (ready x)).r j = (ready x).r j := by
  have l := BootTraceSample.layout h BootSerialAccess.outer.ra
  have sp : (ready x).r RSP = BootWrapped.stack i := (fields x).2.1.trans l.sp
  have hit : Dispatch.Low.Hit (ready x).m (BootWrapped.stack i) false :=
    (fields x).2.2.2.2.hit (l.stable.hit (h.stackPage false))
  suffices target : Guest.RetAccess.destination (ready x) = some 0x100295 by
    generalize ready x = y at sp target ⊢
    refine ⟨target, ?_, rfl, rfl, ?_⟩
    · change y.r RSP + 8 = _
      rw [sp]; rfl
    · intro j ne
      change X86.upd y.r RSP (y.r RSP + 8) j = _
      rw [X86.upd, ite_eq_right ne]
  · have mem : (ServicePlatformRouteSample.called x).m.mem (BootWrapped.stack i) = 0x100295 := by
      have s := save_correct h
      unfold ServicePlatformRouteSample.called BootTraceSample.entry
      generalize save x = z at s ⊢
      let a := z.set 3 (z.m.mem current)
      have slot : a.r RSP - 8 = BootWrapped.stack i := by
        change z.r RSP - 8 = _
        rw [s.sp, BootInterrupt.frame, Nat.add_sub_cancel]
      have write : Dispatch.Low.Hit a.m (a.r RSP - 8) true := by
        rw [slot]; exact s.stackPage true
      have w := (BootCallSite.call_step a BootSerialAccess.outer.ra write).2.2.2.1
      change (BootCallSite.call a BootSerialAccess.outer.ra).m.mem _ = _
      rw [w, slot, X86.upd, ite_eq_left rfl]
      rfl
    rw [Guest.RetAccess.destination, sp, Dispatch.Low.translate hit]
    change some ((ready x).m.mem (BootWrapped.stack i)) = _
    rw [(fields x).2.2.1, mem]

#print axioms vector
#print axioms ret
end FormLang.Architecture.ServicePlatformVoluntaryTrace
