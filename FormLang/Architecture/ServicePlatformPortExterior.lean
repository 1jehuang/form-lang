import FormLang.Architecture.ServicePlatformOnline

namespace FormLang.Architecture.ServicePlatformPortExterior
open Hardware ServicePlatformDma

def packets (w : ServicePlatformBootRun.World) := w.pre ++ requests w.last w.s

/-- Replay both accepted schedules on the same initial exterior. -/
theorem same {w z fuel cap u rs left v qs rest}
    (a : ServicePlatformOnline.meter w fuel = some ((u,rs),left))
    (b : ServicePlatformOnline.meter z cap = some ((v,qs),rest))
    (inputs : packets w = packets z)
    (m : ServiceDma.AgreeOutside ServicePlatform.reserved w.initial z.initial) :
    rs = qs ∧ ServiceDma.AgreeOutside ServicePlatform.reserved
      (ServicePlatformInitBytes.byte u.x) (ServicePlatformInitBytes.byte v.x) := by
  have first := (ServicePlatformOnline.sound a).1.complete.traffic
  have second := (ServicePlatformOnline.sound b).1.complete.traffic
  dsimp only [ServicePlatformTemplateRun.patch] at first second
  have h := first z.initial m
  have k := second z.initial (fun _ _ => rfl)
  unfold packets at inputs
  rw [inputs] at h
  exact ⟨h.2.trans k.2.symm, fun p hp => (h.1 p hp).trans (k.1 p hp).symm⟩

#print axioms same
end FormLang.Architecture.ServicePlatformPortExterior
