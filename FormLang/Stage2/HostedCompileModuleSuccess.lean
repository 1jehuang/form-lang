import FormLang.Stage2.HostedCompileModuleMeasured
import FormLang.Stage2.HostedCompileModuleTotal

/-!
# Successful normalization inside a complete compiler thread

The acquisition cut fixes the occurrence, even if the rest of the compiler
makes more requests. The physical call, the reply seen by the resumed
caller and the sparse measurement refer to the same resolved sections.
Only slot 16's guest instructions are counted. The LinuxExec assumptions
on ordinary memory, immutable code and uninterrupted execution remain.
-/
namespace FormLang.Stage2.HostedCompile
open Artifact (Bytes)
open LinuxExec (State view)
open HostPort (Window Deep Action)
open ProofDriver (Invocation Same)
open ProofGate (Files)
open ProofInbox (Directory Root)
open ProofInbox.Metadata (Inputs)
open ProofSource (Plan)

variable {seed : Bytes} {w : Window} {fuel start dst : Nat} {x y post : State}
  {e : Inputs} {world : Directory} {q : Root} {files : Files} {p : Plan}
  {es tail : List Event} {s t : St} {r v : Invocation}

/-- A one-step C3 changes the caller's control state, not its memory.
Use the actual successful pop, without assuming a second stack mapping. -/
private theorem pop_memory {ip pc : Nat} {b : State} (code : LinuxExec.Block seed ip [.ret])
    (pop : LinuxExec.Steps seed w.env ip b pc post 1) : post.mem = b.mem := by
  cases pop with
  | step fetch tick rest =>
    cases rest
    cases Option.some.inj (fetch.symm.trans code.head)
    simp only [LinuxExec.tick,bind,Option.bind_eq_some_iff] at tick
    obtain ⟨_,_,ret⟩ := tick
    split at ret
    · exact congrArg (fun z : Nat × State => z.2.mem) (Option.some.inj ret).symm
    · contradiction

/-- `v` runs at the real call site. Its whole mapped output is shared by
both the logical frontend and the resumed caller, and agrees with the
canonical sparse invocation `r` even on words outside the job packet. -/
structure ModuleSuccessGuest (seed : Bytes) (w : Window) (post : State) (p : Plan) (t : St)
    (r v : Invocation) : Prop where
  staged : Same (view v.window v.initial).mem (Normalize.input p.source.sections.1 p.source.sections.2)
  input : ModuleGuest.Input p.source.sections.1 p.source.sections.2 (ModuleGuest.named v.window v.initial)
  native : ModuleGuest.Native seed v.window v.initial v.final p
  caller : HostedProof.Guest t.mem (view v.window v.final).mem
  resumed : HostedProof.Guest (HostPort.view w post).mem (view v.window v.final).mem
  output : Same (view v.window v.final).mem (view r.window r.final).mem
  instructions : v.count = r.count
  positive : 0 < v.count

namespace ModuleSuccessGuest
variable (h : ModuleSuccessGuest seed w post p t r v)
include h

theorem status : (HostPort.view w post).mem 17301502 = 0 :=
  (h.resumed 524286 (by decide)).trans h.native.status

theorem count : (HostPort.view w post).mem 17301501 = p.n :=
  (h.resumed 524285 (by decide)).trans h.native.count

theorem size : (HostPort.view w post).mem 17301503 = p.emit.bytes.length :=
  (h.resumed 524287 (by decide)).trans h.native.size

theorem bytes : SelfHost.At (HostPort.view w post).mem 17825792 p.emit.bytes := by
  obtain ⟨_,_,done⟩ := h.native.fetched
  have := done.fit
  exact Resolve.map_span h.resumed h.native.bytes (by omega)

theorem jobs (src : ProofGate.From true files p) :
    ProofJobs.decode true ((HostPort.view w post).mem 17301501)
      (ProofDriver.read (HostPort.view w post).mem 17825792 ((HostPort.view w post).mem 17301503)) =
        some p.emit := by
  rw [h.count,h.size,ProofDriver.read_eq h.bytes]
  exact (ModuleGuest.planned src).wire.mpr rfl

end ModuleSuccessGuest

/-- `Acquired.calls` gives the exact read schedule on `pre`. The reset and
slot 16 form the next two events, followed by the entire given suffix.
In particular the RET and the following thread share the very same `post`. -/
structure ModuleSuccessReturn (seed : Bytes) (w : Window) (fuel : Nat) (e : Inputs) (world : Directory)
    (start : Nat) (x : State) (dst : Nat) (y : State) (es tail : List Event)
    (q : Root) (files : Files) (p : Plan) (s t : St) (r : Invocation) : Prop where
  measured : Normalize.Measured seed files p.source.sections.1 p.source.sections.2 r
  canonical : ModuleGuest.Native seed r.window r.initial r.final p
  ran : ∃ u pre reset ev site caller a b post, ∃ d : Deep w 248, ∃ v : Invocation,
    es = pre ++ [reset,ev] ∧
    Resolve.Acquired seed e world q files s u pre p.source.sections.1 p.source.sections.2 ∧
    Resolve.Normalized seed p u t [reset,ev] ∧ HostedProof.Reset reset ∧
    HostedProof.Dispatch 16 (Normalize.input p.source.sections.1 p.source.sections.2)
      (view v.window v.final).mem ev ∧
    thread seed w fuel e world [] start x (site+31) caller (pre ++ [reset]) ∧
    Action seed w (fun _ => Service seed fuel e world) (pre ++ [reset]) ev site caller a 0x348 b post ∧
    HostPort.Invoke.Run seed d ev site a b v ∧ b.mem = v.final.mem ∧ post.mem = v.final.mem ∧
    thread seed w fuel e world es (site+40) post dst y tail ∧
    ModuleSuccessGuest seed w post p t r v

/-- Identify the actual normalizer return by fetched boundary uniqueness,
not by an independent guest run with a matching status. -/
theorem Resolve.Frontend.physical (h : Resolve.Frontend seed e world q files p s t es)
    (m : Normalize.Measured seed files p.source.sections.1 p.source.sections.2 r)
    (path : thread seed w fuel e world [] start x dst y (es ++ tail)) :
    ModuleSuccessReturn seed w fuel e world start x dst y es tail q files p s t r := by
  obtain ⟨u,pre,mid,cut,acq,norm⟩ := h.cut
  obtain ⟨reset,ev,g,rfl,rst,call,guest⟩ := norm.dispatch
  have split : es = (pre ++ [reset]) ++ [ev] := cut.trans (List.append_assoc pre [reset] [ev]).symm
  rw [split,List.append_assoc (pre ++ [reset]) [ev] tail,List.singleton_append] at path
  obtain ⟨site,caller,a,b,post,d,v,actual,before,act,run,mem,after,staged,loaded,reply,out,n,_⟩ :=
    Normalize.occurrence call norm.span_bound m.at_count path
  have ok := run.launched.verified
  have slot := run.nested.slot
  rw [call.command] at slot
  have native := ModuleGuest.verified_return ok run.nested.entry h.source loaded slot run.nested.steps
  have pop := pop_memory (w := w) (act.landing.block ok) act.pop
  have resumed : HostedProof.Guest (HostPort.view w post).mem (view v.window v.final).mem := by
    intro i hi
    change w.word post.mem (SimdGuest.Host.lower _) = _
    rw [pop]
    exact (act.effect.ram _ (by unfold LinuxSeed.hostWords; omega)).trans (run.nested.output i hi)
  rw [← split] at after
  exact ⟨m,m.split.accept p (ProofGate.plan_iff.mpr h.source),u,pre,reset,ev,site,caller,a,b,post,d,v,
    cut,acq,norm,rst,actual,before,act,run,mem,pop.trans mem,after,staged,loaded,native,
    fun i hi => (guest i hi).trans (reply i hi),resumed,out,n,n.symm ▸ m.positive⟩

end FormLang.Stage2.HostedCompile
