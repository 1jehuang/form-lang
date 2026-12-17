import FormLang.Stage2.HostedCompileProtocol
import FormLang.Stage2.HostedCompileNestedVector
import FormLang.Stage2.HostedCompileNestedProof
import FormLang.Stage2.HostedCompilePhysical

/-!
# The service bodies of slot 23

Realize each event *at* its caller state. The file body includes the
canonical replies for the selected mount and the actual inner operations.
The proof body's direct observation uses the same pair of physical states
as the branch and return sequence. There is no delegated exit effect.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State returnIP)
open LinuxSeed (verify address imageBase)
open HostPort (Window Stack Deep Request Realized)
open HostPort.Nested (Isolated)
open HostPort.CheckedIO (Endpoint)
open ProofGate

variable {seed : Bytes} {ev : Event} {w : Window} {ip start : Nat} {x a b y : State}
  {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event}

open ProofSource (Plan)
open ProofInbox (Path Root Directory)
open ProofInbox.Metadata (Inputs)
open Resolve (Frontend Schedule Mounted Initial Arguments)
open HostPort (Provides Action Fits Replies Command)
open ProofDriver.Budget (ports)

variable {e : Inputs} {world : Directory} {files : Files} {p : Plan} {r : Root} {src : List Nat}
  {file : Bytes} {snap : TermQuote.Snapshot} {s t u z : St} {fs gs : List Event} {fuel : Nat}

variable {exit : Nat} {d : Deep w 256} {q : Path}

structure ProofRun (seed : Bytes) (fuel : Nat) {w : Window} (d : Deep w 256)
    (ev : Event) (ip : Nat) (x y : State) : Prop where
  ran : ∃ es start a b, HostPort.Nested.Run seed d ev ip x y (Port.service seed)
    (Port.impl seed d.host fuel) es start a b ∧
    ∃ state tr, Port.Direct seed d.host fuel a ev.before state es tr b

inductive Execution (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory) (ev : Event) (ip : Nat) (x : State) :
    Nat → State → Prop where
  | fresh {pc v} : Local seed ev → Body seed w ev ip x pc v → Execution seed w fuel e world ev ip x pc v
  | read {d : Deep w 256} {q : Path} {src : List Nat}
      {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event} {v} :
      Resolve.Read e world q src ev →
      FileRun seed d ev ip x v (HostedFile.Ingress.canonical (e.packet q)) wr f es →
      Execution seed w fuel e world ev ip x 0x348 v
  | bad {d : Deep w 256} {q : Path}
      {wr : HostedFile.WriteReplies} {f : HostedFile.St} {es : List Event} {v} :
      Resolve.BadRead e world q ev →
      FileRun seed d ev ip x v (HostedFile.Ingress.canonical (e.packet q)) wr f es →
      Execution seed w fuel e world ev ip x 0x348 v
  | malformed {d : Deep w 256} {rd : HostedFile.ReadReplies} {wr : HostedFile.WriteReplies}
      {f : HostedFile.St} {v} : Resolve.LongRead ev → FileRun seed d ev ip x v rd wr f [] →
      Execution seed w fuel e world ev ip x 0x348 v
  | vector {d : Deep w 256} {start : Nat} {a b v : State} : VectorCall seed ev →
      HostPort.Nested.Run seed d ev ip x v (fun _ _ => False) (fun _ _ _ _ _ _ => False) [] start a b →
      Execution seed w fuel e world ev ip x 0x348 v
  | proof {d : Deep w 256} {v} : ev.command = 21 → ProofRun seed fuel d ev ip x v →
      Execution seed w fuel e world ev ip x 0x348 v

abbrev implementation (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory) : HostPort.Implementation :=
  fun _ => Execution seed w fuel e world

abbrev thread (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory) :=
  Realized seed w (fun _ => Service seed fuel e world) (implementation seed w fuel e world)

theorem Execution.proof_only (h : Execution seed w fuel e world ev ip x exit y) (cmd : ev.command = 21) :
    exit = 0x348 ∧ ProofRun seed fuel d ev ip x y := by
  cases h with
  | fresh call =>
    cases call with
    | reset r => have := r.command; omega
    | guest lo hi => omega
  | read h | bad h | malformed h => have := h.command; omega
  | vector h => have := h.command; omega
  | proof _ ran => exact ⟨rfl,ran⟩

theorem Service.realize (h : Service seed fuel e world ev) (ok : verify seed = true)
    (stack : Stack w) (deep : Deep w (256+131072)) (iso : Isolated w) (req : Request seed w ev ip x) :
    ∃ exit y, Execution seed w fuel e world ev ip x exit y ∧ Endpoint seed w ev ip x exit y := by
  have d : Deep w 256 := deep.shorten (by decide)
  cases h with
  | fresh call =>
    obtain ⟨_,_,body,edge⟩ := call.realize ok stack (deep.shorten (by decide)) req
    exact ⟨_,_,.fresh call body,edge⟩
  | read r =>
    obtain ⟨f,es,wr,path,post,last⟩ := r.nested
    have call := FileCall.mk r.command path post last
    obtain ⟨y,run⟩ := call.nested req ok stack d iso
    exact ⟨_,y,.read r run,run.endpoint⟩
  | bad r =>
    obtain ⟨_,_,_,call⟩ := r.nested
    obtain ⟨y,run⟩ := call.nested req ok stack d iso
    exact ⟨_,y,.bad r run,run.endpoint⟩
  | malformed rd wr h =>
    obtain ⟨_,call⟩ := h.nested rd wr
    obtain ⟨y,run⟩ := call.nested req ok stack d iso
    exact ⟨_,y,.malformed h run,run.endpoint⟩
  | vector call =>
    obtain ⟨y,_,_,_,run⟩ := call.nestedWith req ok stack d iso (fun _ _ => False) (fun _ _ _ _ _ _ => False)
    exact ⟨_,y,.vector call run,run.endpoint⟩
  | proof src j =>
    obtain ⟨y,es,start,a,b,run,direct⟩ := j.nested src req ok stack deep iso d
    exact ⟨_,y,.proof (d := d) j.driver.command ⟨es,start,a,b,run,direct⟩,run.endpoint⟩

theorem Services.provide (h : Services seed fuel e world es) (ok : verify seed = true) (stack : Stack w)
    (deep : Deep w (256+131072)) (iso : Isolated w) :
    Provides seed w (implementation seed w fuel e world) [] es := by
  intro pre ev rest eq ip x req
  exact (h ev (eq.symm ▸ List.mem_append_right _ (.head _))).realize ok stack deep iso req

end FormLang.Stage2.HostedCompile
