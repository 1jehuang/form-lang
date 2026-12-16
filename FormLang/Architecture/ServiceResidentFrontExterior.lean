import FormLang.Architecture.ServiceResidentPrime
import FormLang.Architecture.ServiceResidentDma

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce

/-- The post-probe byte projection retains the input RAM on both sides of the reservation. -/
theorem original {ram cpu plan x} (boot : Startup.Run ram cpu plan x) :
    Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved (Prime.image x.m.mem) ram := by
  intro a off
  refine Eq.trans ?_ (ServiceResidentDma.load_outside resident_pages ram a off)
  apply ServicePlatformInitBytes.readback _ x
  unfold ServiceResidentDma.reserved at off
  by_cases low : a < 0x100000
  · exact ServiceResidentWipe.Scrub.startup_low boot _ (by omega)
  · exact boot.armed.high _ (by omega)

theorem original_frame {ram cpu plan x} {m : BootByteWalk.Bytes} (boot : Startup.Run ram cpu plan x)
    (outside : ∀ a, ¬ServiceResidentWipe.Written a → m a = Prime.image x.m.mem a) :
    Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved m ram ∧
      ServiceResidentPages.Ready resident m := by
  refine ⟨?_, ServiceResidentWipe.ready_frame (Prime.pages boot.armed (.refl _)) outside⟩
  intro a off
  refine (outside a ?_).trans (original boot a off)
  unfold ServiceResidentDma.reserved at off
  unfold ServiceResidentWipe.Written ServiceResidentWipe.Scanned
  omega

#print axioms original
#print axioms original_frame
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
