import FormLang.Stage2.ModuleGuestReject
import FormLang.Stage2.ModuleGuestSafe

/-!
# Native module splitting from the actual large mailbox

Entry supplies the machine ABI, not an arithmetic or address-safety
certificate. The same safety proof applies on the refusal paths. The
five diagnostic families in `Rejected` are sufficient, not a claim that
they exhaust all inputs rejected by the normalizer.
-/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource
open LinuxExec (Entry State Steps Window returnIP)
open LinuxSeed (verify address imageBase)
open ProofGate (From Files)

variable {bs : Artifact.Bytes} {w : Window} {x y : State} {p : Plan}
  {imp root : Cells} {files : Files} {code count start n : Nat}

theorem verified_plan (ok : verify bs = true) (entry : Entry w x)
    (plan : Planned true imp root p) (input : Input imp root (named w x)) :
    ∃ y, Native bs w x y p :=
  verified_of_safe ok entry (Safety.safe_of_entry ok entry) plan input

theorem verified_execute (ok : verify bs = true) (entry : Entry w x) (src : From true files p)
    (input : Input p.source.sections.1 p.source.sections.2 (named w x)) :
    ∃ y, Native bs w x y p := verified_plan ok entry (planned src) input

theorem verified_return (ok : verify bs = true) (entry : Entry w x) (src : From true files p)
    (input : Input p.source.sections.1 p.source.sections.2 (named w x))
    (addr : address bs 16 = some (imageBase + start)) (steps : Steps bs w.env start x returnIP y n) :
    Native bs w x y p := by
  obtain ⟨z,done⟩ := verified_execute ok entry src input
  exact done.unique ok addr steps ▸ done

theorem Rejected.verified (bad : Rejected imp root code count) (ok : verify bs = true)
    (entry : Entry w x) (input : Input imp root (named w x)) :
    ∃ y, NativeDiagnostic bs w x y code count :=
  bad.verified_of_safe ok entry (Safety.safe_of_entry ok entry) input

end FormLang.Stage2.ModuleGuest
