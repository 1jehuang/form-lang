import FormLang.Stage2.HostedCompileLink

/-!
# The mounted compiler from its entry to either halt or a measurement gap

The finite audit covers only the proof services actually reached. Stopping
before an unmeasured call is not evidence for a returned failure flag. A
normal return, including an early translation error, preserves the saved
driver operands, resource table and initial nonzero exit status.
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

open ProofInbox (load observations)
open ProofDriver.Budget (Incomplete)

inductive Finished (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) (r : Root)
    (files : Files) (p : Plan) (s z : St) : List Event → Prop where
  | stopped {first last} {t : St} : Frontend seed e world r files p s t first →
      Stopped seed files t z last → Finished seed fuel e world r files p s z (first ++ last)
  | judged {pre} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes} :
      Transaction seed fuel e world r files p s z pre ev snap file →
      Finished seed fuel e world r files p s z (pre ++ [ev])

structure PendingAudit (seed : Bytes) (fuel : Nat) (e : Inputs) (world : Directory) (r : Root)
    (files : Files) (p : Plan) (s z : St) (es : List Event) : Prop where
  chain : ∃ t first last snap file, Frontend seed e world r files p s t first ∧
    Unmeasured seed fuel files p t z last snap file ∧ es = first ++ last

theorem PendingAudit.cut (h : PendingAudit seed fuel e world r files p s z es) :
    Run B.entry s B.before_487 z es ∧ Services seed fuel e world es ∧ Incomplete seed fuel (sent z) := by
  obtain ⟨_,_,_,_,_,pre,post,rfl⟩ := h.chain
  obtain ⟨_,built,_⟩ := post.chain
  exact ⟨pre.path.trans post.path,pre.calls.services.append built.services,post.problem⟩

theorem outcome (ok : verify seed = true) (page : Ingress.Page) (wr : HostedFile.WriteReplies)
    (mount : Mounted e world) (initial : Initial e r s) (fit : Fits s)
    (loaded : load (observations e.env) e.path = some files) (src : From true files p) (fuel : Nat) :
    (∃ z es, PendingAudit seed fuel e world r files p s z es) ∨
      ∃ z es, Finished seed fuel e world r files p s z es := by
  obtain ⟨t,first,pre⟩ := Resolve.frontend ok page wr mount initial loaded src
  rcases pre.ready.decide_build ok src (pre.fits fit) fuel with
    ⟨_,_,stop⟩ | ⟨_,_,_,_,gap⟩ | ⟨_,_,_,_,_,checked⟩
  · exact .inr ⟨_,_,.stopped pre stop⟩
  · exact .inl ⟨_,_,_,_,_,_,_,pre,gap,rfl⟩
  · exact .inr ⟨_,_,.judged ⟨t,first,_,pre,checked,rfl⟩⟩

namespace Gate

theorem numbers (k c : Nat) : 39 ≤ diagnostic k c ∧ diagnostic k c ≤ 58 := by
  unfold diagnostic
  repeat' first | split | omega

theorem range (m : Nat → Nat) (no : result m ≠ 0) : 39 ≤ result m ∧ result m ≤ 61 := by
  rw [result,ite_eq_right (mt (success m).mpr no)]
  unfold failure
  have := numbers (m 12007) (m 12008)
  repeat' first | split | omega

end Gate

namespace Finished
variable (h : Finished seed fuel e world r files p s z es)
include h

theorem path : Run B.entry s B.halt z es := by
  cases h with
  | stopped a b => exact a.path.trans b.path
  | judged t => exact t.path

theorem services : Services seed fuel e world es := by
  cases h with
  | stopped a b => exact a.calls.services.append (fun _ hit => .fresh (b.calls _ hit))
  | judged t => exact t.services

theorem fits (fit : Fits s) : Fits z := h.path.fits fit h.services.replies

theorem args : Arguments s z := by
  cases h with
  | stopped a b => exact a.args.trans b.args
  | judged t => exact t.args

theorem error (no : z.mem 75 ≠ 0) : (34 ≤ z.mem 75 ∧ z.mem 75 ≤ 61) ∨ z.mem 75 = 99 := by
  cases h with
  | stopped _ b =>
    have := b.status
    simp only [List.mem_cons,List.not_mem_nil,or_false] at this
    rcases this with h | h | h | h | h <;> rw [h] <;> decide
  | judged c =>
    obtain ⟨_,_,_,_,⟨_,_,j⟩,_⟩ := c.chain
    have eq : z.mem 75 = Gate.result _ := congrFun j.final 75
    rw [eq] at no ⊢
    have := Gate.range _ no
    omega

theorem checked (yes : z.mem 75 = 0) :
    ∃ pre ev snap file, es = pre ++ [ev] ∧ Transaction seed fuel e world r files p s z pre ev snap file := by
  cases h with
  | stopped _ b => have := b.status; simp [yes] at this
  | judged c => exact ⟨_,_,_,_,rfl,c⟩

end Finished

end FormLang.Stage2.HostedCompile
