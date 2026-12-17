import FormLang.Stage2.LinuxStartRefusal
import FormLang.Stage2.LinuxStartDiagnostic
import FormLang.Stage2.HostedCompileModuleMeasured

/-!
# Linux refusal from the measured normalizer

The bound is on one guest, not on the caller, host or proof jobs. The
failed load and the five direct source diagnostics have their own paths.
Here the input is the mounted closure and any measured nonzero status.
Neither a proposed plan nor a file list from the build record is used.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP view)
open HostPort (Window Deep Event)
open HostedDriver (Build Transfer requestState discard errorBytes)
open HostedCompile (EarlyFiles ModuleMeasuredReturn)
open HostedCompile.Normalize (input)
open HostedCompile.Jobs (diagnostic)
open HostedCompile.Resolve (Acquired ModuleMeasured)
open ProofInbox (observations load)
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)
open ProofDriver (Invocation)
open ProofDriver.Budget (invoke)

variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer} {logs : List Event}
  {files : Files} {imp root : Cells} {limit : Nat} {r : Invocation}

structure MeasuredRefusal (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) (files : Files) (imp root : Cells) (limit : Nat) (r : Invocation) : Prop
    extends FailureHistory j w prog x final k logs where
  loaded : load (observations j.input.env) j.input.path = some files
  cause : ∃ s pre mid, k.calls = pre ++ mid ∧
    Acquired j.seed j.input j.world j.root files (requestState k.caller) s pre imp root ∧
    ModuleMeasured j.seed imp root limit r s k.compiler mid

/-- The reverse direction requires the actual reached failure site, not
just an exit code or the existence of a non-accepting proof transcript. -/
theorem Machine.measured_failure (setup : Machine j w prog x) :
    (ProofInbox.load (observations j.input.env) j.input.path = some files ∧ Resolved true files imp root ∧
      invoke j.seed limit 16 (input imp root) = some r ∧ (view r.window r.final).mem 524286 ≠ 0) ↔
    ∃ final k logs, MeasuredRefusal j w prog x final k logs files imp root limit r := by
  constructor
  · rintro ⟨loaded,res,eval,nz⟩
    obtain ⟨_,_,s,l,launch⟩ := setup.prepare
    obtain ⟨z,_,pre,mid,h,front,last⟩ := HostedCompile.earlyModuleMeasured setup.verified scratch j.wr
      setup.mount launch.ready.initial loaded res eval nz
    obtain ⟨_,_,run⟩ := l.reject setup launch h
    exact ⟨_,discard s z (pre ++ mid),_,run.history setup,loaded,_,pre,mid,rfl,front,last⟩
  · rintro ⟨_,_,_,h⟩
    obtain ⟨_,_,_,_,front,last⟩ := h.cause
    exact ⟨h.loaded,front.resolved,last.eval,last.nonzero⟩

namespace MeasuredRefusal
variable (h : MeasuredRefusal j w prog x final k logs files imp root limit r)
include h

/-- The compiler and the service agree on the whole returned guest window,
not only the status, count and size. Keep the same read prefix and CALL. -/
theorem physical :
    HostedProof.Guest k.result (view r.window r.final).mem ∧
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256, ∃ start a b pre mid,
      k.calls = pre ++ mid ∧ pre.filterMap HostedCompile.fetch =
        HostedCompile.Resolve.names j.input.path j.root.dir files ∧
      EarlyFiles j.seed f j.fuel j.input j.world start a returnIP b k.calls ∧
      ModuleMeasuredReturn j.seed e.host j.fuel j.input j.world start a returnIP b pre mid imp root limit r := by
  obtain ⟨_,pre,mid,split,front,last⟩ := h.cause
  obtain ⟨d,e,f,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call,_,_,reads,_⟩ := h.chain
  have inside := call.interior
  rw [split] at inside
  exact ⟨last.guest,d,e,f,_,_,_,pre,mid,split,front.calls.observed,reads,last.physical inside⟩

/-- The bytes are the two modeled stderr events. They are not a claim
about eventual terminal delivery. -/
theorem reported :
    let code := (view r.window r.final).mem 524286
    ProofGate.plan true files = none ∧ k.result 75 = diagnostic code ∧
    logs.map HostPort.Log.text = [errorBytes (diagnostic code),[10]] ∧
    (final.reg .rdi).toNat = 1 ∧ k.packets = [] := by
  obtain ⟨_,_,_,_,_,last⟩ := h.cause
  have run := h.toFailureHistory.run
  have denied : ProofGate.plan true files = none := by
    obtain ⟨_,_,_,_,_,_,_,_,early,_⟩ := run.chain
    have failed := early.rejected.denied
    rwa [HostedCompile.admission,h.loaded,Option.bind_some] at failed
  have id : k.result 75 = diagnostic ((view r.window r.final).mem 524286) := last.diagnostic
  exact ⟨denied,id,by rw [run.diagnostic_bytes,id],run.exit.2.2.1,run.no_publish.2.1⟩

end MeasuredRefusal
end FormLang.Stage2.LinuxStart
