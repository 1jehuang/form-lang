import FormLang.Architecture.ServiceLoaded
import FormLang.Architecture.ServiceSupervisor
import FormLang.Backend.X64ShippedPaired
import FormLang.Backend.X64StagedPolicy
import FormLang.Backend.X64StagedReceipt

/-! Concrete checked request: increment 41, with the decrement-zero sentinel.
The template and staged image are distinct embedded ELF terms. The environment
supplies the gate flag transformation and a continuous UART readiness bound.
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

theorem supervisor : ServiceSupervisor.Coverage staged ∧
    ServiceSupervisor.Block staged 0x150b ⟨X64SetupCheck.expected.toArray⟩ :=
  let h := ServiceSupervisor.certified admission
  ⟨h,h.setup staged_setup⟩

/-- The two initial yield dispatches contribute 44 additional counted steps.
This theorem does not take an assumed schedule, acceptance or response. -/
theorem loaded (scratch : Sys.X86Trap.St) (gf : Nat → Nat) (retire : BootInterrupt.Hook)
    {B : Nat} {lsr : Nat → Nat} (w : Within B lsr) :
    ∃ p : Pair staged B lsr, ServiceLoaded.Result p wire scratch gf retire ∧
      p.counted + 44 ≤ 23019 + 2*rowBound B ∧
      Receipt.readPair wire = some (some 42,some 255) ∧
      released staged 33 wire = some (some 42,some 255) := by
  obtain ⟨p,h⟩ := ServiceLoaded.execute admission staged_exit frames scratch gf retire w
  have cost := h.cost
  rw [lengths.1,lengths.2] at cost
  exact ⟨p,h,cost,by rw [h.decoded,staged_answers.1],by rw [h.post.release,staged_answers.1]⟩

theorem loaded_ready (scratch : Sys.X86Trap.St) (gf : Nat → Nat) :
    ∃ p : Pair staged 1 (fun _ => 0x20), ServiceLoaded.Result p wire scratch gf ServiceResume.silent ∧
      p.counted + 44 ≤ 24855 ∧ ∃ j, ServiceFinish.observe p = some (wire,33,j) := by
  obtain ⟨p,h,cost,_⟩ := loaded scratch gf ServiceResume.silent within_ready
  obtain ⟨j,out,_⟩ := h.observed
  exact ⟨p,h,cost,j,out⟩

end FormLang.Backend.X64StagedRun
