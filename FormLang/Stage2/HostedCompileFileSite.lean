import FormLang.Stage2.HostedCompileObservations
import FormLang.Stage2.HostedFileIngress

/-!
# Every nested file call, including the last unsuccessful request

Read the path at the file slot's actual entry and the transfer and report
at its RET. The same slot-20 service runs on an overlong pathname but
performs no inner operations. Do not identify a successful transfer with
a usable compiler input: empty and NUL-containing files distinguish them.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Deep Action)
open ProofGate.FileSlot (service impl Native mem)
open ProofInbox (Directory Path observations ReadCall)
open ProofInbox.Metadata (Inputs)
open Resolve (BadRead LongRead Mounted Schedule)
open HostedFile.Ingress (canonical Request Result out)

variable {seed : Bytes} {w : Window} {d : Deep w 256} {e : Inputs} {world : Directory}
  {start ip stop exit fuel dst cap : Nat} {x y a b : State} {es fs more : List Event} {ev : Event}
  {q : Path} {g : ProofGate.Ingress.Page} {s z : St}

/-- Both sides of the call are parts of this one compiler execution. -/
structure FileSite (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory)
    (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event) (ev : Event) (fs : List Event)
    (ip : Nat) (x y : State) : Prop where
  split : ∃ caller post, thread seed w fuel e world [] start a (ip+31) caller es ∧
    Action seed w (fun _ => Service seed fuel e world) es ev ip caller x 0x348 y post ∧
    thread seed w fuel e world (es ++ [ev]) (ip+40) post stop b fs

/-- The supplied mount is only used for well-formed requests. -/
structure MountedAt (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event)
    (ev : Event) (fs : List Event) (q : Path) (dst cap : Nat) : Prop where
  ran : ∃ ip x y pc u v packets wr t g,
    FileSite seed w fuel e world start a stop b es ev fs ip x y ∧
    HostPort.Nested.Run seed d ev ip x y service (impl seed d.host) packets pc u v ∧
    Native seed d.host u ev.before (canonical (e.packet q)) wr t packets v ∧
    ReadCall (observations e.env) e.path q dst cap ∧ Request g e q dst cap (mem d.host u) ∧
    Result e world q dst cap (mem d.host v) ∧
    (∀ i, i < LinuxSeed.hostWords → ev.after i = mem d.host v i)

theorem mounted_at (path : thread seed w fuel e world [] start a stop b (es ++ ev :: fs))
    (mount : Mounted e world) (cmd : ev.command = 20) (d : Deep w 256)
    (call : ReadCall (observations e.env) e.path q dst cap) (req : Request g e q dst cap ev.before) :
    MountedAt seed d fuel e world start a stop b es ev fs q dst cap := by
  obtain ⟨_,_,_,_,_,_,_,_,before,act,body,after,_⟩ := file_call path cmd req.accepted d
  obtain ⟨_,_,_,run,native⟩ := body.ran
  have packets := (mount.fits call).packets call mount.honest
  exact ⟨_,_,_,_,_,_,_,_,_,g,⟨_,_,before,act,after⟩,run,native,call,req.mapped native.start,
    packets.native call mount.honest req native,fun i hi =>
      (run.matches native.ret i hi).trans (native.ret.ram i hi).symm⟩

theorem MountedAt.unusable (h : MountedAt seed d fuel e world start a stop b es ev fs q dst cap)
    (bad : ProofInbox.source (observations e.env) q dst cap = none) :
    (ev.after 50005 = 0 ∧ ev.after 50006 = 0 ∧ ev.after 50007 ≠ 0) ∨
    (ev.after 50005 = 1 ∧ world q = some (e.packet q).body ∧
      (ev.after 50006 = 0 ∨ 0 ∈ Artifact.codes (e.packet q).body)) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,res,same⟩ := h.ran
  rw [same 50005 (by decide),same 50006 (by decide),same 50007 (by decide)]
  rw [res.source] at bad
  split at bad
  · rename_i pass
    obtain ⟨_,bytes,_,entry⟩ := res.success pass
    refine .inr ⟨pass,entry,?_⟩
    rw [← bytes]
    split at bad <;> first | assumption | contradiction
  · rename_i failed
    have no := mt res.pass_iff.mpr failed
    left
    refine ⟨?_,?_,mt res.diagnostic.mp failed⟩
    · rw [res.pass,ite_eq_right no]
    rw [res.actual]
    cases eq : out e q dst cap with
    | none => rfl
    | some xs => simp [eq] at no

theorem Execution.malformed_only (h : Execution seed w fuel e world ev ip x exit y)
    (cmd : ev.command = 20) (none : HostPath.request ev.before = .none) :
    exit = 0x348 ∧ ∃ rd wr t, FileRun seed d ev ip x y rd wr t [] := by
  cases h with
  | fresh call =>
    cases call with
    | reset r => have := r.command; omega
    | guest lo hi => omega
  | read raw | bad raw =>
    obtain ⟨_,_,_,_,req,_⟩ := raw.request
    rw [req.accepted] at none; contradiction
  | malformed _ run => exact ⟨rfl,_,_,_,run⟩
  | vector call => have := call.command; omega
  | proof cmd => omega

theorem malformed_at (path : thread seed w fuel e world [] start a stop b (es ++ ev :: fs))
    (bad : LongRead ev) (d : Deep w 256) :
    ∃ ip x y rd wr t, FileSite seed w fuel e world start a stop b es ev fs ip x y ∧
      FileRun seed d ev ip x y rd wr t [] ∧ ev.after 50005 = 0 ∧
      HostedFile.report (mem w y) = .fail (HostedFile.Header.diag ev.before) := by
  obtain ⟨site,_,u,_,v,_,before,act,body,after⟩ := path.at_event
  obtain ⟨rfl,_,_,_,run⟩ := Execution.malformed_only (d := d) body bad.command bad.rejected
  obtain ⟨_,_,_,nested,native⟩ := run.ran
  have map := nested.endpoint.effect.ram
  have failed := native.post.status
  rw [HostedFile.result,bad.rejected] at failed
  have obs : HostedFile.report ev.after = .fail (HostedFile.Header.diag ev.before) := by
    refine Eq.trans ?_ failed
    unfold HostedFile.report; congr 1 <;> exact nested.matches native.ret _ (by decide)
  refine ⟨_,_,_,_,_,_,⟨_,_,before,act,after⟩,run,congrArg HostedFile.Report.pass obs,?_⟩
  refine Eq.trans ?_ obs
  unfold HostedFile.report; congr 1 <;> exact map _ (by decide)

/-- Quantification over decompositions fixes the occurrence, even when
both the command and its input RAM happen to repeat. -/
structure FileHistory (seed : Bytes) {w : Window} (d : Deep w 256) (fuel : Nat) (e : Inputs)
    (world : Directory) (start : Nat) (a : State) (stop : Nat) (b : State) (es : List Event) : Prop where
  mounted : ∀ {pre ev rest q dst cap g}, es = pre ++ ev :: rest → ev.command = 20 →
    ReadCall (observations e.env) e.path q dst cap → Request g e q dst cap ev.before →
    MountedAt seed d fuel e world start a stop b pre ev rest q dst cap
  malformed : ∀ {pre ev rest}, es = pre ++ ev :: rest → LongRead ev →
    ∃ ip x y rd wr t, FileSite seed w fuel e world start a stop b pre ev rest ip x y ∧
      FileRun seed d ev ip x y rd wr t [] ∧ ev.after 50005 = 0 ∧
      HostedFile.report (mem w y) = .fail (HostedFile.Header.diag ev.before)

theorem file_history (path : thread seed w fuel e world [] start a stop b es)
    (mount : Mounted e world) (d : Deep w 256) : FileHistory seed d fuel e world start a stop b es := by
  constructor
  · intro pre ev rest q dst cap g split cmd call req
    rw [split] at path
    exact mounted_at path mount cmd d call req
  · intro pre ev rest split bad
    rw [split] at path
    exact malformed_at path bad d

variable {pre rest : List Event} {src : ProofJobs.Cells}

namespace FileHistory
variable (h : FileHistory seed d fuel e world start a stop b es) (split : es = pre ++ ev :: rest)
include h split

theorem read (good : Resolve.Read e world q src ev) :
    ∃ dst cap, MountedAt seed d fuel e world start a stop b pre ev rest q dst cap ∧
      fetch ev = some (q,src) ∧ world q = some (e.packet q).body ∧ src = Artifact.codes (e.packet q).body := by
  obtain ⟨_,_,_,call,req,_⟩ := good.request
  exact ⟨_,_,h.mounted split good.command call req,good.fetch_eq,good.exact.1,good.exact.2.1⟩

theorem failed (bad : BadRead e world q ev) :
    ∃ dst cap, MountedAt seed d fuel e world start a stop b pre ev rest q dst cap ∧
      ProofInbox.source (observations e.env) q dst cap = none := by
  obtain ⟨_,_,_,call,req,_,failed⟩ := bad.request
  exact ⟨_,_,h.mounted split bad.command call req,failed⟩

end FileHistory

end FormLang.Stage2.HostedCompile
