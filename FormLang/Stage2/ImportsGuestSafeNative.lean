import FormLang.Stage2.ImportsGuestSafeDfs
import FormLang.Stage2.ImportsGuestNative

/-!
# Slot 9 safety and native execution

Verification identifies the shipped lowering and the private Linux entry
supplies word representation. Neither instruction safety nor its proof
requires a well-formed snapshot. The semantic conclusions additionally
require the admitted large-arena data at that entry. They do not certify
host file reads, RAM staging by a caller or the CALL instruction itself.
-/
namespace FormLang.Stage2.ImportsGuest
open ProofJobs ProofImports SelfHost SelfHost.Stage1
open LinuxSeed (verify address imageBase)
open LinuxExec (Window Entry returnIP Steps)

variable {bs : Artifact.Bytes} {w : Window} {x y : LinuxExec.State} {files : List File}
  {imports root : Cells} {start n : Nat}

/-- All reached offsets in slot 9 are safe on any private entry. -/
theorem safe_of_entry (ok : verify bs = true) (entry : Entry w x) : Safe w x := by
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  apply Safety.reachable lower
  exact ⟨fun i => entry.rel.word (r := i.val) (by omega),fun _ h => entry.rel.mword h⟩

/-- Forward execution through RET, for every admitted resolver outcome. -/
theorem verified_execute (ok : verify bs = true) (entry : Entry w x)
    (snap : Snapshot true files) (input : Input (named w x) files) :
    ∃ y, Native bs w x y files :=
  verified_execute_of_safe ok entry (safe_of_entry ok entry) snap input

/-- A closed snapshot yields the resolved data in the returned frame. -/
theorem verified_resolved (ok : verify bs = true) (entry : Entry w x)
    (closed : Resolved true files imports root) (input : Input (named w x) files) :
    ∃ y t, Invocation bs w x y t ∧ Result (named w y) imports root :=
  verified_resolved_of_safe ok entry (safe_of_entry ok entry) closed input

/-- Any observed return at the verified address agrees with the resolver. -/
theorem verified_return (ok : verify bs = true) (entry : Entry w x)
    (snap : Snapshot true files) (input : Input (named w x) files)
    (addr : address bs 9 = some (imageBase+start)) (steps : Steps bs w.env start x returnIP y n) :
    Native bs w x y files :=
  verified_return_of_safe ok entry (safe_of_entry ok entry) snap input addr steps

end FormLang.Stage2.ImportsGuest
