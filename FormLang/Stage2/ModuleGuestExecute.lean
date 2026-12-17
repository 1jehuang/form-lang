import FormLang.Stage2.ModuleGuestNative
import FormLang.Stage2.ModuleGuestRoot
import FormLang.Stage2.ModuleGuestTrie
import FormLang.Stage2.ModuleGuestRule
import FormLang.Stage2.ModuleGuestLogic

/-! Complete execution of the shipped module splitter from a normalized
large mailbox. The source plan supplies the grammar and scope proofs. It
does not supply the existence, success or final state of a machine run. -/
namespace FormLang.Stage2.ModuleGuest
open ProofJobs ProofSource SelfHost
open LinuxExec (Window State Entry Steps returnIP)
open LinuxSeed (verify address imageBase)
open ProofGate (From Files)

variable {p : Plan} {s : St} {imp root : Cells} {files : Files}
  {bs : Artifact.Bytes} {w : Window} {x y : State} {start n : Nat}

/-- From the single selector and the normalized input to the computed
job stream. All four local execution interfaces have concrete proofs. -/
theorem run (ok : Planned true imp root p) (input : Input imp root s) :
    ∃ t, Run B.entry s B.halt t ∧ Result p s t :=
  split_path Root.api Rules.api (Expansion.api Trie.api) ok input

theorem execute (src : From true files p) (input : Input p.source.sections.1 p.source.sections.2 s) :
    ∃ t, Run B.entry s B.halt t ∧ Result p s t := run (planned src) input

/-- The measured ISA lowering of the very same path on the slot recovered
from the Linux seed. No native arithmetic assumption is used here. -/
theorem isa (ok : verify bs = true) (src : From true files p) {a : Isa.MSt}
    (input : Input p.source.sections.1 p.source.sections.2 (NamedScalar.view 23 a)) :
    ∃ t b c, NamedControl.Path B.entry B.entry (NamedScalar.view 23 a) B.halt t c ∧
      Isa.Steps program.code 0 a program.code.length b c ∧ NamedScalar.view 23 b = t ∧
      Result p (NamedScalar.view 23 a) t := by
  obtain ⟨t,⟨c,path⟩,result⟩ := execute src input
  have lower : NamedControl.lower B.entry = some program.code := (verified_code ok).1.lowered
  obtain ⟨b,steps,eq⟩ := NamedControl.lower_correct lower (s := a) path
  exact ⟨t,b,c,path,steps,eq,result⟩

theorem verified_of_safe (ok : verify bs = true) (entry : Entry w x) (safe : Safe w x)
    (plan : Planned true imp root p) (input : Input imp root (named w x)) :
    ∃ y, Native bs w x y p := by
  obtain ⟨_,path,done⟩ := run plan input
  obtain ⟨y,call⟩ := verified_run ok entry safe path
  exact ⟨y,call.native done⟩

/-- Replay supplies the native fetches and carry test only, not any
proposed module bytes or a successful guest return code. -/
theorem replay (ok : verify bs = true) (entry : Entry w x) (src : From true files p)
    (input : Input p.source.sections.1 p.source.sections.2 (named w x))
    (addr : address bs 16 = some (imageBase + start))
    (checked : TermGuest.replay bs w.env n start x = some y) :
    Steps bs w.env start x returnIP y n ∧ Native bs w x y p := by
  obtain ⟨_,path,done⟩ := execute src input
  obtain ⟨steps,call⟩ := replay_invocation ok entry path addr checked
  exact ⟨steps,call.native done⟩

end FormLang.Stage2.ModuleGuest
