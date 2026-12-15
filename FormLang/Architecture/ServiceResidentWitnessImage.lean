import FormLang.Architecture.ServiceResidentImage
import FormLang.Architecture.ServiceResidentWitnessElf

/-! Admission of the complete embedded resident. The CALL checks locate the
sites and their targets, not the dynamic behavior of the C controller. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf
open ServiceResidentImage

theorem resident_image : ServiceResidentImage.check resident := by
  simp only [check, Bool.and_eq_true, guest_iff]
  refine ⟨⟨⟨⟨resident_pages, ?_⟩, ?_⟩, resident_checks⟩, ?_⟩
  · simp only [layout, ServiceResidentPages.field, residentView.le, resident_size]
    decide +kernel
  · simp only [startup, ServicePilotMode.entryCheck, ServicePilotMode.check,
      ServicePilotMode.startup, ServicePilotMode.segments, ServicePilotMode.gdtr,
      ServicePilotPorts.check, ServicePilotReset.initialCheck, Bool.and_eq_true, checked_slice]
    decide +kernel
  · simp only [linked, target, residentView.le, resident_size, Bool.and_eq_true, checked_slice]
    decide +kernel

#print axioms resident_image

end FormLang.Architecture.ServiceResidentWitnessElf
