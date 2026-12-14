import FormLang.Backend.X64ShippedAccept
import FormLang.Backend.X64GuestExit
import FormLang.Architecture.BootExitToReset
import FormLang.Architecture.ServiceCapstone

/-! Policy checks for the embedded staged request. Only the paired image and
receipt gates are premises. The payload, budgets and code slices are read
from the same image through its certified tree view. -/
namespace FormLang.Backend.X64StagedPolicy
open X64 X64ShippedAccept Sys.KBootPages Architecture ServiceCertificate ServicePolicy

private theorem staged_slice (a e : Nat) :
    (staged.extract a e).data.toList = sliceG stagedView.tree.get? a (e-a) := by
  rw [stagedView.extract, List.toList_toArray]

theorem staged_exit : Guest.Exit.check staged = true := by
  rw [Guest.Exit.check, staged_slice]
  decide +kernel

theorem staged_setup : BootExitToReset.SetupBytes staged := by
  rw [BootExitToReset.SetupBytes, BootSerialAccess.span, staged_slice]
  decide +kernel

theorem staged_shim : Guest.Shim.check staged = true := by
  rw [Guest.Shim.check, Guest.Shim.region, staged_slice]
  decide +kernel

theorem staged_payload (t : Tenant) :
    (Placement.layout staged t && validInput staged t) = true := by
  cases t <;> simp only [Placement.layout, validInput, word, entry, stagedView.le] <;>
    decide +kernel

theorem staged_sentinel : sentinel staged = true := by
  simp only [sentinel, word, entry, stagedView.le]
  decide +kernel

theorem staged_ticks (i : Bool) : ServiceCapstone.ticks staged i = 3 := by
  cases i <;> rw [ServiceCapstone.ticks, entry, stagedView.le] <;> decide +kernel

theorem staged_answers : answer staged .a = some 42 ∧ answer staged .b = some 255 := by
  simp only [answer, job, word, entry, stagedView.le]
  decide +kernel

variable (p : PairedImage.accept staged) (r : Receipt.accept staged)
include p r

theorem staged_certificate : ServiceCertificate.accept staged = true := by
  rw [ServiceCertificate.accept, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨⟨p,r⟩, List.all_eq_true.mpr (fun t _ => staged_payload t)⟩

theorem staged_checkedWire :
    checkedWire staged = some (Receipt.transcript (some 42) (some 255)) := by
  refine admission_iff.mpr ⟨staged_certificate p r, staged_shim, ?_⟩
  rw [staged_answers.1, staged_answers.2]

theorem staged_service :
    ServiceCapstone.check staged = some (Receipt.transcript (some 42) (some 255)) := by
  rw [ServiceCapstone.check, ite_eq_left ⟨staged_ticks false, staged_ticks true⟩]
  exact service_iff.mpr ⟨staged_sentinel, staged_checkedWire p r⟩

end FormLang.Backend.X64StagedPolicy
