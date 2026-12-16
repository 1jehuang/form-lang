import FormLang.Architecture.ServiceResidentOuterReturn
import FormLang.Architecture.ServiceResidentScrubFinish

/-! Exterior byte preservation for the fixed 64-bit resident projection. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Outer
open Backend.X64 (XSt)
open ServiceResidentDma (reserved)
open ServicePilotLiveDecode (bytes)
open BootByteWalk (Bytes)
open ServiceResident

private theorem of_wiped {x w : XSt}
    (same : ServiceResidentWipe.wipe resident (bytes w) = ServiceResidentWipe.wipe resident (bytes x)) :
    Hardware.ServiceDma.AgreeOutside reserved (bytes w) (bytes x) := by
  have h := clean (Keeps.refl w)
  rw [same] at h
  exact fun a off => (h a off).symm.trans (clean (Keeps.refl x) a off)

theorem endpoint {mem x status j xs v w tag} (p : Charge.Endpoint mem x status j xs v w tag) :
    Hardware.ServiceDma.AgreeOutside reserved (bytes w) (bytes v) := by
  cases tag with
  | online | waiting => rw [p.1]; exact (Keeps.refl v).bytes
  | stopped => rw [p.2]; exact (ret v _).bytes
  | rejected =>
    obtain ⟨_, _, _, shut, rfl⟩ := p
    exact of_wiped shut.same

open ServiceResidentWipe.Scrub in
theorem early {x status j xs} (head : Raw.Head x status j xs) (txt : Text (bytes x)) :
    ∃ w, Abort.Rejected x w ∧ Mapped w 0x1003da false 20523 ∧
      Hardware.ServiceDma.AgreeOutside reserved (bytes w) (bytes x) := by
  suffices ∃ w, Abort.Rejected x w ∧
      ServiceResidentWipe.wipe resident (bytes w) = ServiceResidentWipe.wipe resident (bytes x) by
    obtain ⟨w, r, same⟩ := this
    exact ⟨w, r, ⟨ret_link (clean := false) (txt.of_wiped Return.wipeCode same) r.eax,
      (same_pages Return.wipeCode).mp r.ready⟩, of_wiped same⟩
  cases head with
  | malformed _ _ _ _ frame r => exact ⟨_, r, frame.same⟩
  | interrupted _ _ bad => exact ⟨_, bad.result, bad.frame.same⟩

#print axioms endpoint
#print axioms early
end FormLang.Architecture.ServiceResidentWitnessElf.Outer
