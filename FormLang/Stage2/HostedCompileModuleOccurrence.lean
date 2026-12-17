import FormLang.Stage2.HostedCompileModuleSuccess
import FormLang.Stage2.HostedCompileOutcome

/-!
# The unique successful slot-16 occurrence

The actual caller returns to the branch just after normalization. The suffix
continues on that very state, whether it stops in translation, finishes the
proof dialogue or only reaches the request. Commands are counted in the
outer compiler list, not recursively in a service's own event list.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State view)
open HostPort (Window)
open ProofDriver (Invocation)
open ProofGate (Files)
open ProofInbox (Directory Root observations)
open ProofInbox.Metadata (Inputs)
open ProofSource (Plan)

variable {seed file : Bytes} {w : Window} {fuel start dst : Nat} {x y : State}
  {e : Inputs} {world : Directory} {q : Root} {files : Files} {p : Plan}
  {es first last : List Event} {s t z : St} {r : Invocation} {snap : TermQuote.Snapshot}

theorem Resolve.RoundCommands.counts {ns : List Nat}
    (h : RoundCommands (observations e.env) e.path q files ns) :
    ns.count 20 = files.length ∧ ns.count 16 = 0 ∧ ns.count 21 = 0 ∧ ns.count 1 = ns.count 9 := by
  induction h with
  | first => simp
  | retry _ _ ih => simp [List.count_replicate,ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]

theorem Resolve.Frontend.commands (h : Frontend seed e world q files p s t first) :
    ∃ prior, RoundCommands (observations e.env) e.path q files prior ∧
      first.map HostPort.Event.command = prior ++ [1,9,1,16] := by
  obtain ⟨_,_,_,rfl,acq,m⟩ := h.cut
  obtain ⟨prior,rounds,eq⟩ := acq.commands
  exact ⟨prior,rounds,by rw [List.map_append,eq,m.commands,List.append_assoc]; rfl⟩

theorem Built.commands (h : Built seed files p t z es snap file) :
    ∃ vector : Bool, es.map HostPort.Event.command = beforeRaw p ++ [1,7] ++
      (if vector then [37] else []) := by
  obtain ⟨_,_,_,_,_,_,c,tail,_,rfl⟩ := h.chain
  rw [List.map_append,c.commands]
  cases tail with
  | scalar => exact ⟨false,rfl⟩
  | vector call => exact ⟨true,by rw [List.map_singleton,call.command]; rfl⟩

/-- An incomplete prefix does not yet contain slot 21. -/
inductive Continuation (p : Plan) : Bool → List Nat → Prop where
  | stopped {ns : List Nat} : (ns = [] ∨ ns = [1,8] ∨ ns = [1,7] ∨ ns = [1,8,1,7]) →
      Continuation p false ns
  | candidate (pending vector : Bool) : Continuation p pending
      (beforeRaw p ++ [1,7] ++ (if vector then [37] else []) ++ if pending then [] else [21])

theorem Continuation.counts {pending : Bool} {ns : List Nat} (h : Continuation p pending ns) :
    ns.count 20 = 0 ∧ ns.count 16 = 0 ∧ (pending = true → ns.count 21 = 0) := by
  cases h with
  | stopped eq => rcases eq with rfl|rfl|rfl|rfl <;> decide
  | candidate pending vector =>
    unfold beforeRaw
    split <;> cases vector <;> cases pending <;> decide

structure Occurrence (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory)
    (start : Nat) (x : State) (dst : Nat) (y : State) (es : List Event) (q : Root)
    (files : Files) (p : Plan) (s : St) (r : Invocation) (pending : Bool) : Prop where
  cut : ∃ t first last, es = first ++ last ∧ Resolve.Frontend seed e world q files p s t first ∧
    ModuleSuccessReturn seed w fuel e world start x dst y first last q files p s t r ∧
    Continuation p pending (last.map HostPort.Event.command)

variable {pending : Bool}

theorem Occurrence.counts
    (h : Occurrence seed w fuel e world start x dst y es q files p s r pending) :
    let ns := es.map HostPort.Event.command
    ns.count 20 = files.length ∧ ns.count 16 = 1 ∧ (pending = true → ns.count 21 = 0) := by
  obtain ⟨_,_,_,rfl,front,_,rest⟩ := h.cut
  obtain ⟨_,rounds,eq⟩ := front.commands
  obtain ⟨fileCount,zero,no,_⟩ := rounds.counts
  obtain ⟨f,g,l⟩ := rest.counts
  simp [eq,fileCount,zero,no,f,g]
  exact l

theorem Finished.occurrence (h : Finished seed fuel e world q files p s z es)
    (m : Normalize.Measured seed files p.source.sections.1 p.source.sections.2 r)
    (path : thread seed w fuel e world [] start x dst y es) :
    Occurrence seed w fuel e world start x dst y es q files p s r false := by
  cases h with
  | stopped front stop =>
    refine ⟨_,_,_,rfl,front,front.physical m path,.stopped ?_⟩
    rcases stop.commands with ⟨eq,_⟩ | ⟨eq,_⟩ | ⟨eq,_⟩
    · exact .inl eq
    · exact .inr (.inl eq)
    · exact .inr (.inr eq)
  | @judged pre ev _ _ tx =>
    obtain ⟨_,first,last,front,checked,rfl⟩ := tx.chain
    obtain ⟨_,built,_⟩ := checked.chain
    obtain ⟨vector,ns⟩ := built.commands
    rw [List.append_assoc] at path
    refine ⟨_,first,last ++ [ev],List.append_assoc ..,front,front.physical m path,?_⟩
    rw [List.map_append,ns,List.map_singleton,tx.last]
    exact .candidate false vector

theorem PendingAudit.occurrence (h : PendingAudit seed fuel e world q files p s z es)
    (m : Normalize.Measured seed files p.source.sections.1 p.source.sections.2 r)
    (path : thread seed w fuel e world [] start x dst y es) :
    Occurrence seed w fuel e world start x dst y es q files p s r true := by
  obtain ⟨_,_,_,_,_,front,post,rfl⟩ := h.chain
  obtain ⟨_,built,_⟩ := post.chain
  obtain ⟨vector,ns⟩ := built.commands
  refine ⟨_,_,_,rfl,front,front.physical m path,?_⟩
  rw [ns]
  simpa only [ite_true,List.append_nil] using Continuation.candidate (p := p) true vector

end FormLang.Stage2.HostedCompile
