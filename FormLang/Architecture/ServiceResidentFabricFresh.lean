import FormLang.Architecture.ServiceResidentFabricSwitch
import FormLang.Architecture.ServiceResidentEnrollExecute

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

private theorem keepByte (m : Bytes) (x : XSt) (a : Nat) (h : Safe a) :
    Scrub.Low.byte (backing m x) a = Scrub.Low.byte x a := by
  unfold Scrub.Low.byte backing cell
  simp only [Nonce.Shared.fill_safe _ _ _ ((Nonce.Shared.aligned a).mpr h)]

/-- Preserve the template, idle peer and zero arena in the resident projection. -/
theorem fresh {ram x} (f : Preemption.Fresh ram x) (m : Bytes) :
    Preemption.Fresh ram (backing m x) := by
  refine ⟨fun a lo hi => (Nonce.Shared.fill_safe m x.m.mem a ?_).trans (f.text a lo hi),
    (Nonce.Shared.fill_safe m x.m.mem 0x113000 (by decide)).trans f.idle,
    fun a lo hi => (keepByte m x a ?_).trans (f.clean a lo hi)⟩
  all_goals
    constructor
    · unfold ServiceResidentDma.reserved; omega
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

theorem prepared {x : XSt}
    (t : Scrub.Text (ServicePilotLiveDecode.bytes x) ∧ Controller.CleanStage x) (m : Bytes) :
    Scrub.Text (ServicePilotLiveDecode.bytes (backing m x)) ∧ Controller.CleanStage (backing m x) := by
  refine ⟨ServiceResidentBus.text t.1 (fun a h => congrArg UInt8.ofNat (keepByte m x a h)),
    fun a lo hi => (keepByte m x a ?_).trans (t.2 a lo hi)⟩
  constructor
  · unfold ServiceResidentDma.reserved; omega
  · intro u
    cases u <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

#print axioms fresh
#print axioms prepared

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
