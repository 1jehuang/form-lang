import FormLang.Stage2.HostedCompileModuleFailure
import FormLang.Stage2.HostedCompileDispatch

/-!
# The returning normalizer at the compiler's final call

The sparse invocation used to construct a local reply is not the guest
reported here. Split the supplied compiler thread at its last event, read
the staged sections at that physical guest entry, and identify its actual
return with the verified Named refusal by boundary uniqueness.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State view)
open HostPort (Window Deep Action)
open ProofInbox (Directory)
open ProofInbox.Metadata (Inputs)
open ProofDriver (Invocation Same)
open ProofJobs (Cells)

variable {seed : Bytes} {w : Window} {fuel : Nat} {e : Inputs} {world : Directory}
  {start dst site exit : Nat} {x y a b : State} {ev : Event} {pre mid : List Event}
  {s t : St} {imp root : Cells} {code count : Nat} {d : Deep w 248} {r : Invocation}

/-- The service RET sees the guest's actual memory. The caller resumes
from the post-state of that same action and executes no more services. -/
structure ModuleReturn (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory)
    (start : Nat) (x : State) (dst : Nat) (y : State) (pre mid : List Event)
    (imp root : Cells) (code count : Nat) : Prop where
  ran : ∃ reset ev site caller a b post, ∃ d : Deep w 248, ∃ r : Invocation,
    mid = [reset,ev] ∧ HostedProof.Reset reset ∧
    HostedProof.Dispatch 16 (Normalize.input imp root) (view r.window r.final).mem ev ∧
    thread seed w fuel e world [] start x (site+31) caller (pre ++ [reset]) ∧
    Action seed w (fun _ => Service seed fuel e world) (pre ++ [reset]) ev site caller a 0x348 b post ∧
    HostPort.Invoke.Run seed d ev site a b r ∧ b.mem = r.final.mem ∧
    thread seed w fuel e world ((pre ++ [reset]) ++ [ev]) (site+40) post dst y [] ∧
    Same (view r.window r.initial).mem (Normalize.input imp root) ∧
    ModuleGuest.Input imp root (ModuleGuest.named r.window r.initial) ∧
    ModuleGuest.NativeDiagnostic seed r.window r.initial r.final code count

private theorem normalizer_only (h : Execution seed w fuel e world ev site a exit b)
    (cmd : ev.command = 16) :
    exit = 0x348 ∧ ∃ d : Deep w 248, ∃ r, HostPort.Invoke.Run seed d ev site a b r := by
  cases h with
  | fresh _ body =>
    cases body with
    | reset rst => have := rst.command; omega
    | guest _ _ run => exact ⟨rfl,_,_,run⟩
  | read h | bad h | malformed h => have := h.command; omega
  | vector h => have := h.command; omega
  | proof h => omega

/-- Only the mapped part of the reply comes from the physical guest.
Outside it both overlays retain the caller's original words. -/
private theorem actual_dispatch {g : ProofDriver.RAM}
    (call : HostedProof.Dispatch 16 (Normalize.input imp root) g ev)
    (run : HostPort.Invoke.Run seed d ev site a b r) :
    HostedProof.Dispatch 16 (Normalize.input imp root) (view r.window r.final).mem ev := by
  refine ⟨call.command,call.input,?_⟩
  funext i
  by_cases hi : i < LinuxSeed.hostWords
  · exact run.matches i hi
  have off : ¬ (16777216 ≤ i ∧ i < 33554432) := fun h => hi h.2
  simp only [call.after,HostedProof.overlay,ite_eq_right off]

private theorem actual_diagnostic (run : HostPort.Invoke.Run seed d ev site a b r)
    (cmd : ev.command = 16) (bad : ModuleGuest.Rejected imp root code count)
    (loaded : ModuleGuest.Input imp root (ModuleGuest.named r.window r.initial)) :
    ModuleGuest.NativeDiagnostic seed r.window r.initial r.final code count := by
  have ok := run.launched.verified
  obtain ⟨z,target,_,addr,steps,diag⟩ := bad.fetched ok run.nested.entry loaded
  have slot := run.nested.slot
  rw [cmd] at slot
  have same : target = r.start := Nat.add_left_cancel (Option.some.inj (addr.symm.trans slot))
  subst target
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  obtain ⟨_,rfl,_⟩ := steps.boundary_unique file (.inl rfl) run.nested.steps (.inl rfl)
  exact diag

/-- The list split fixes the occurrence, even if another slot-16 call
appears in the prefix. The verified seed and guest ABI follow from the
implementation at this event, not from an independent replay. -/
theorem Resolve.ModuleFailureExact.physical
    (h : Resolve.ModuleFailureExact seed imp root code count s t mid)
    (bad : ModuleGuest.Rejected imp root code count)
    (path : thread seed w fuel e world [] start x dst y (pre ++ mid)) :
    ModuleReturn seed w fuel e world start x dst y pre mid imp root code count := by
  obtain ⟨reset,ev,g,split,rst,call⟩ := h.dispatch
  rw [split,← show (pre ++ [reset]) ++ [ev] = pre ++ [reset,ev] from
    List.append_assoc pre [reset] [ev]] at path
  obtain ⟨site,caller,a,_,b,post,before,act,body,after⟩ := path.at_event
  obtain ⟨rfl,d,r,run⟩ := normalizer_only body call.command
  have staged : Same (view r.window r.initial).mem (Normalize.input imp root) :=
    fun i hi => (run.nested.input i hi).symm.trans (call.input i hi)
  obtain ⟨large,data⟩ := Normalize.fields imp root
  have loaded : ModuleGuest.Input imp root (ModuleGuest.named r.window r.initial) :=
    ⟨(staged 524284 (by decide)).trans large,SelfHost.Stage1.At_frame data
      fun i _ hi => staged i (Nat.lt_trans hi (Normalize.room h.span_bound))⟩
  exact ⟨reset,ev,site,caller,a,b,post,d,r,split,rst,actual_dispatch call run,before,act,
    run,run.memory,after,staged,loaded,actual_diagnostic run call.command bad loaded⟩

end FormLang.Stage2.HostedCompile
