import FormLang.Stage2.HostedCompileFrontend
import FormLang.Stage2.HostedCompileDecision
import FormLang.Stage2.HostedCompileRootFailureRead
import FormLang.Stage2.HostedCompileGuardFailureLongRead

/-!
# Compiler services through the proof gate

The outer event sequence fixes each file name and header, the exact
candidate, and the proof response. `Service` classifies its calls for
lowering. File operations are reads only. A compiler command can never
be a publication. Even the proof error path returns the same descriptor.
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
open HostPort (Fits Replies Command)
open ProofDriver.Budget (ports)

variable {e : Inputs} {world : Directory} {files : Files} {p : Plan} {r : Root} {src : List Nat}
  {file : Bytes} {snap : TermQuote.Snapshot} {s t u z : St} {fs gs : List Event} {fuel : Nat}

inductive Service (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) : Event → Prop where
  | fresh {ev : Event} : Local seed ev → Service seed fuel e world ev
  | read {q : Path} {src : List Nat} {ev : Event} : Resolve.Read e world q src ev → Service seed fuel e world ev
  | bad {q : Path} {ev : Event} : Resolve.BadRead e world q ev → Service seed fuel e world ev
  | malformed {ev : Event} (rd : HostedFile.ReadReplies) (wr : HostedFile.WriteReplies) :
      Resolve.LongRead ev → Service seed fuel e world ev
  | vector {ev : Event} : VectorCall seed ev → Service seed fuel e world ev
  | proof {files : Files} {p : Plan} {s t : St} {ev : Event} : From true files p → Judged seed fuel p s t ev → Service seed fuel e world ev

abbrev Services (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) (es : List Event) := ∀ ev ∈ es, Service seed fuel e world ev

theorem Service.command (service : Service seed fuel e world ev) : Command ev := by
  cases service with
  | fresh call => exact call.command
  | read h | bad h | malformed _ _ h => have := h.command; exact ⟨by omega,by omega,fun _ => by omega⟩
  | vector h => have := h.command; exact ⟨by omega,by omega,fun _ => by omega⟩
  | proof _ j => have := j.driver.command; exact ⟨by omega,by omega,fun _ => by omega⟩

theorem Service.bound (service : Service seed fuel e world ev) (fit : HostPort.Bounded ev.before) :
    HostPort.Bounded ev.after := by
  cases service with
  | fresh call => exact call.bounded fit
  | read h => exact h.bound fit
  | bad h => obtain ⟨_,_,_,file⟩ := h.nested; exact file.bounded fit
  | malformed rd wr h => obtain ⟨_,file⟩ := h.nested rd wr; exact file.bounded fit
  | vector h => exact h.bounded
  | proof _ j => exact j.driver.bounded

theorem Service.no_write (service : Service seed fuel e world ev) (isFile : ev.command = 20) :
    ev.before 50000 ≤ 2 := by
  cases service with
  | fresh call =>
    cases call with
    | reset h => have := h.command; omega
    | guest lo hi => omega
  | read h | bad h => obtain ⟨_,_,_,_,req,_⟩ := h.request; exact req.reading
  | malformed _ _ h => exact Nat.le_of_eq h.reading
  | vector h => have := h.command; omega
  | proof _ j => have := j.driver.command; omega

namespace Services

theorem append (first : Services seed fuel e world es) (last : Services seed fuel e world fs) :
    Services seed fuel e world (es ++ fs) := List.forall_mem_append.mpr ⟨first,last⟩

theorem replies (h : Services seed fuel e world es) : Replies es := fun _ hit => (h _ hit).bound

theorem contract (h : Services seed fuel e world es) : HostPort.Contract (fun _ => Service seed fuel e world) es := by
  refine ⟨?_,fun _ hit => (h _ hit).command,h.replies⟩
  suffices ∀ history, HostPort.Dialogue (fun _ => Service seed fuel e world) history es from this []
  induction es with
  | nil => exact fun _ => .nil
  | cons ev es ih => exact fun _ => .cons (h _ (.head _)) (ih (fun _ hit => h _ (.tail _ hit)) _)

end Services

theorem Resolve.Schedule.services {jobs} (h : Schedule seed e world jobs es) :
    Services seed fuel e world es := by
  induction h with
  | nil => intro _ hit; cases hit
  | file ok _ ih => exact List.forall_mem_cons.mpr ⟨.read ok,ih⟩
  | silent ok _ ih => exact List.forall_mem_cons.mpr ⟨.fresh ok,ih⟩

theorem Built.services (h : Built seed files p s t es snap file) : Services seed fuel e world es := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := h.chain
  apply Services.append (fun _ hit => .fresh (c.calls _ hit))
  cases tail with
  | scalar => intro _ hit; cases hit
  | vector call => intro _ hit; cases List.mem_singleton.mp hit; exact .vector call

theorem Checked.services (h : Checked seed fuel files p s t es ev snap file) (origin : From true files p) :
    Services seed fuel e world (es ++ [ev]) := by
  obtain ⟨_,b,j⟩ := h.chain
  apply b.services.append
  intro _ hit
  cases List.mem_singleton.mp hit
  exact .proof origin j

/-- Complete starting and ending state of the caller, whether or not the
proof driver accepted its last request. -/
structure Transaction (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) (r : Root)
    (files : Files) (p : Plan) (s z : St) (es : List Event) (ev : Event) (snap : TermQuote.Snapshot)
    (file : Bytes) : Prop where
  chain : ∃ t first last, Frontend seed e world r files p s t first ∧
    Checked seed fuel files p t z last ev snap file ∧ es = first ++ last

namespace Transaction
variable (h : Transaction seed fuel e world r files p s z es ev snap file)
include h

theorem path : Run B.entry s B.halt z (es ++ [ev]) := by
  obtain ⟨_,_,_,pre,post,rfl⟩ := h.chain
  rw [List.append_assoc]
  exact pre.path.trans post.path

theorem services : Services seed fuel e world (es ++ [ev]) := by
  obtain ⟨_,_,_,pre,post,rfl⟩ := h.chain
  rw [List.append_assoc]
  exact pre.calls.services.append (post.services pre.source)

theorem args : Arguments s z := by
  obtain ⟨_,_,_,pre,post,_⟩ := h.chain
  exact pre.args.trans post.arguments

theorem fits (fit : Fits s) : Fits z := h.path.fits fit h.services.replies

theorem last : ev.command = 21 := by
  obtain ⟨_,_,_,_,⟨_,_,j⟩,_⟩ := h.chain
  exact j.driver.command

end Transaction

end FormLang.Stage2.HostedCompile
