import FormLang.Stage2.HostedCompileFileSite
import FormLang.Stage2.HostedCompileEarly

/-!
# Physical file histories on a pre-plan compiler return

Keep the exact position in the original compiler event list. Only the
successful prefix contributes to the source schedule. If another file
call takes place it is last, and its service either returns no usable
source or rejects the path before any nested command.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State)
open HostPort (Window Deep)
open ProofGate.FileSlot (mem)
open ProofInbox (Directory Path observations)
open ProofInbox.Metadata (Inputs)
open Resolve (BadRead LongRead Mounted Schedule)

variable {seed : Bytes} {w : Window} {e : Inputs} {world : Directory}
  {start stop fuel : Nat} {a b : State} {es : List Event} {s z : St}

/-- The optional final file operation. The word inspected for empty
or NUL-containing input is from the same invocation as the OS result. -/
inductive LastRead (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (pre : List Event) :
    List Event → Prop where
  | none : LastRead seed d fuel e world start a stop b pre []
  | mounted {q : Path} {ev : Event} {dst cap : Nat} : BadRead e world q ev →
      MountedAt seed d fuel e world start a stop b pre ev [] q dst cap →
      ProofInbox.source (observations e.env) q dst cap = .none →
      LastRead seed d fuel e world start a stop b pre [ev]
  | malformed {ev : Event} {ip : Nat} {x y : State} {rd : HostedFile.ReadReplies}
      {wr : HostedFile.WriteReplies} {t : HostedFile.St} : LongRead ev →
      FileSite seed w fuel e world start a stop b pre ev [] ip x y →
      FileRun seed d ev ip x y rd wr t [] → ev.after 50005 = 0 →
      HostedFile.report (mem w y) = .fail (HostedFile.Header.diag ev.before) →
      LastRead seed d fuel e world start a stop b pre [ev]

structure EarlyFiles (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event) : Prop where
  all : FileHistory seed d fuel e world start a stop b es
  order : ∃ jobs prior tail, es = prior ++ tail ∧ Schedule seed e world jobs prior ∧
    prior.filterMap fetch = jobs ∧ LastRead seed d fuel e world start a stop b prior tail ∧
    ∀ pre ev after, prior = pre ++ ev :: after → ev.command = 20 →
      ∃ q src dst cap, MountedAt seed d fuel e world start a stop b pre ev (after ++ tail) q dst cap ∧
        fetch ev = some (q,src) ∧ world q = some (e.packet q).body ∧ src = Artifact.codes (e.packet q).body

theorem Early.files (h : Early seed e world s z es)
    (path : thread seed w fuel e world [] start a stop b es) (mount : Mounted e world) (d : Deep w 256) :
    EarlyFiles seed d fuel e world start a stop b es := by
  have all := file_history path mount d
  obtain ⟨jobs,prior,tail,calls,split,last⟩ := h.trace
  refine ⟨all,jobs,prior,tail,split,calls,calls.observed,?_,?_⟩
  · rcases last with rfl | ⟨ev,rfl,⟨q,bad⟩ | bad⟩
    · exact .none
    · obtain ⟨_,_,actual,failed⟩ := all.failed (rest := []) split bad
      exact .mounted bad actual failed
    obtain ⟨_,_,_,_,_,_,site,run,zero,report⟩ := all.malformed (rest := []) split bad
    exact .malformed bad site run zero report
  intro pre ev after pos cmd
  have hit : ev ∈ prior := pos.symm ▸ List.mem_append_right _ (.head _)
  obtain ⟨q,src,read⟩ := calls.sources ev hit cmd
  rw [pos,List.append_assoc,List.cons_append] at split
  exact ⟨q,src,all.read split read⟩

end FormLang.Stage2.HostedCompile
