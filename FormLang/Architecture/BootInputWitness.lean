import FormLang.Architecture.ServiceCertificate
import FormLang.Backend.X64GuestShim

/-!
The static check in `scripts/proof-witness/Check.lean` observes `validate` on
one staged ELF. This module proves what a successful check certifies, not a
kernel computation over that external file. Neither check establishes loader
placement, authentication, or the existence of a machine run.
-/
namespace FormLang.Architecture.BootInputWitness
open Backend.X64 Sys.KBootPages ServiceCertificate

/-- Pin both requests, not just the shape of the input pages. Check the
service gate before reconstructing a potentially unbounded code list. -/
def validate (b : ByteArray) : Bool :=
  ServiceCertificate.accept b && Guest.Shim.check b &&
  decide ((job b .a).input = 41 ∧ (job b .a).code = [1] ∧
          (job b .b).input = 0 ∧ (job b .b).code = [2])

structure Witness (b : ByteArray) : Prop where
  service : ServiceCertificate.accept b
  image : PairedImage.accept b
  receipt : Receipt.accept b
  layout : ∀ t, Placement.layout b t
  shim : Guest.Shim.check b
  inputs : ∀ t, PairedService.Input b t (job b t)
  requests : (job b .a).input = 41 ∧ (job b .a).code = [1] ∧
             (job b .b).input = 0 ∧ (job b .b).code = [2]

theorem validate_iff {b : ByteArray} : validate b ↔ Witness b := by
  simp only [validate, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨service, shim⟩, requests⟩
    obtain ⟨image, receipt⟩ := gate service
    exact ⟨service, image, receipt, fun t => (inputs service t).job, shim,
      inputs service, requests⟩
  · intro w
    exact ⟨⟨w.service, w.shim⟩, w.requests⟩

/-- In particular, either guest's short or surplus gas invalidates a witness. -/
theorem reject_gas {b : ByteArray} (t : Tenant) (bad : word b t 2 ≠ word b t 1) :
    validate b = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have input := (validate_iff.mp h).inputs t
  exact bad (input.gas.trans input.count.symm)

end FormLang.Architecture.BootInputWitness
