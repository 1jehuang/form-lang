import FormLang.Architecture.ServiceOutcome
import FormLang.Architecture.ServiceStart
import FormLang.Backend.X64ShippedPaired
import FormLang.Backend.X64StagedPolicy
import FormLang.Backend.X64StagedReceipt

/-! Concrete checked request: increment 41, with the decrement-zero sentinel.
The template and staged image are distinct embedded ELF terms. The environment
supplies the gate flag transformation and the per-row UART readiness bound.
There is no assumed checker verdict, exit frame, successful schedule or reply. -/
namespace FormLang.Backend.X64StagedRun
open X64 X64ShippedAccept X64ShippedPaired X64StagedPolicy Architecture
open ServiceCertificate ServiceRun BootSerialReturn

def wire := Receipt.transcript (some 42) (some 255)

theorem admission : ServiceCapstone.check staged = some wire :=
  staged_service staged_paired staged_receipt

theorem frames (i : Bool) : ServiceStart.frameCheck staged i = true := by
  cases i <;> simp only [ServiceStart.frameCheck,ServiceStart.word,BootCacheWalk.byteImageMem,
    stagedView.le] <;> decide +kernel

theorem lengths : (job staged .a).code.length = 1 ∧ (job staged .b).code.length = 1 := by
  simp only [job,List.length_map,List.length_range,word,Sys.KBootPages.entry,stagedView.le]
  decide +kernel

/-- Includes the call-site bytes not covered by the general admission check. -/
theorem reset_link : BootSerialAccess.Linked staged ∧
    staged.extract (BootExitToReset.reset.target - 0xff000) (0x1cb0+100) =
      ⟨Scrub.resetBytes.toArray⟩ := by
  have h := BootExitSetup.sites_of_check admission staged_setup
  exact ⟨h.1,h.2.2.2.2⟩

theorem request (gf : Nat → Nat) {B : Nat} {lsr : Nat → Nat} (w : Within B lsr) :
    ∃ p : Pair staged B lsr, Outcome p wire ∧ p.a.guest.gf = gf ∧ p.d.guest.gf = gf ∧
      p.counted ≤ 22975 + 2*rowBound B ∧ released staged 33 wire = some (some 42,some 255) := by
  obtain ⟨p,h,a,d,cost⟩ := bounded admission staged_exit gf w
  rw [lengths.1,lengths.2] at cost
  refine ⟨p,h,a,d,cost,?_⟩
  rw [h.release,staged_answers.1]

/-- Always-ready model: an inhabited execution with a numerical upper bound
on the named slices, not on total boot time. -/
theorem ready (gf : Nat → Nat) :
    ∃ p : Pair staged 1 (fun _ => 0x20), Outcome p wire ∧ p.counted ≤ 24811 ∧
      released staged 33 wire = some (some 42,some 255) := by
  obtain ⟨p,h,_,_,cost,reply⟩ := request gf within_ready
  exact ⟨p,h,cost,reply⟩

end FormLang.Backend.X64StagedRun
