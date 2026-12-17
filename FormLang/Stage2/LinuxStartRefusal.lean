import FormLang.Stage2.LinuxStartRejected
import FormLang.Stage2.HostedCompileEarlyFiles
import FormLang.Stage2.HostedCompileLoadStop
import FormLang.Stage2.HostedCompileModuleReturn

/-!
# A physical refusal before any proof plan or publication

The driver and compiler share the state at their call boundary. The file
operations and the returning module guest below are those of this compiler
thread. Neither the source files nor a plan stored in the build record
are trusted: the former are derived from the mount and the latter is not
used. The model allows the two diagnostic writes to succeed.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Deep Event Action view)
open HostedDriver (Build Transfer St EarlyExit Motion requestState discard Thread service implementation depth)
open HostedCompile (EarlyFiles LoadStop ModuleReturn)
open HostedCompile.Resolve (ModuleFailureExact Acquired)
open ProofInbox (observations)
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)

variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer} {logs : List Event}
  {files : Files} {imp root : Cells} {code count : Nat}

/-- Cut the real driver just before and just after the only compiler CALL.
Its continuation contains exactly the stderr writes, never a publisher.
An occurrence of the failed normalizer is pinned to this same chain. -/
structure FailureHistory (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  chain : ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
    ∃ y z t pc a b ip caller u v post start l r,
    Loaded j w prog x y z ∧ EarlyExit j (initial w z) k t logs ∧
    Driver.Run j.seed d z final (service k) (implementation j k d.host) (k.issued ++ logs) pc a b t ∧
    Thread j k d.host [] pc a (ip+31) caller [] ∧
    Action j.seed d.host (service k) [] k.compile ip caller u 0x348 v post ∧
    Thread j k d.host [k.compile] (ip+40) post returnIP b logs ∧
    HostPort.Nested.Run j.seed e k.compile ip u v
      (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
      (HostedCompile.implementation j.seed e.host j.fuel j.input j.world) k.calls start l r ∧
    HostPort.Returned e.host l k.compiler r ∧
    (view w r).mem 75 = k.result 75 ∧
    EarlyFiles j.seed f j.fuel j.input j.world start l returnIP r k.calls ∧
    ∀ {imp root code count s pre mid}, k.calls = pre ++ mid → ModuleGuest.Rejected imp root code count →
      ModuleFailureExact j.seed imp root code count s k.compiler mid →
      ModuleReturn j.seed e.host j.fuel j.input j.world start l returnIP r pre mid imp root code count

theorem Rejected.history (h : Rejected j w prog x final k logs) (setup : Machine j w prog x) :
    FailureHistory j w prog x final k logs := by
  obtain ⟨_,_,_,_,_,_,d,loaded,c,path⟩ := h.chain
  have room : Deep d.host depth := d.host_deep setup.deep
  have e : Deep d.host 256 := room.shorten (by decide)
  have f : Deep e.host 256 := e.host_deep (room.shorten (by decide))
  have m : Motion j k d.host _ _ _ _ logs := ⟨path.interior,path.returned⟩
  obtain ⟨_,_,_,_,_,before,act,compiled,after⟩ := m.compiler e
  rw [HostedDriver.Transfer.rest,ite_eq_right c.failed] at after
  obtain ⟨_,_,_,call,ret⟩ := compiled.ran
  refine ⟨d,e,f,_,_,_,_,_,_,_,_,_,_,_,_,_,_,loaded,c,path,before,act,after,call,ret,
    d.host_mapped.mp (e.host_mapped.mp ret.ram) 75 (by decide),c.rejected.files call.interior setup.mount f,?_⟩
  intro imp root code count s pre mid split bad stop
  have inside := call.interior
  rw [split] at inside
  exact stop.physical bad inside

theorem FailureHistory.run (h : FailureHistory j w prog x final k logs) : Rejected j w prog x final k logs := by
  obtain ⟨d,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,load,c,path,_⟩ := h.chain
  exact ⟨_,_,_,_,_,_,d,load,c,path⟩

/-- These are properties of a Linux execution, not of its exit status alone. -/
structure LoadRefusal (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop extends FailureHistory j w prog x final k logs where
  cause : LoadStop j.seed j.input j.world j.root (requestState k.caller) k.compiler k.calls

/-- The reverse direction reads the source failure from the actual reached
branch. An exit of one in isolation could instead indicate publication failure. -/
theorem Machine.load_failure (setup : Machine j w prog x) :
    ProofInbox.load (observations j.input.env) j.input.path = none ↔
      ∃ final k logs, LoadRefusal j w prog x final k logs := by
  refine ⟨fun bad => ?_,fun ⟨_,_,_,h⟩ => h.cause.failed setup.paths.valid⟩
  obtain ⟨_,_,s,loaded,launch⟩ := setup.prepare
  obtain ⟨z,es,h,why⟩ := (HostedCompile.earlyLoad setup.verified scratch j.wr setup.mount
    launch.ready.initial launch.suffix).mp bad
  obtain ⟨_,_,run⟩ := loaded.reject setup launch h
  exact ⟨_,discard s z es,_,run.history setup,why⟩

structure ModuleRefusal (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) (files : Files) (imp root : Cells) (code count : Nat) : Prop
    extends FailureHistory j w prog x final k logs where
  loaded : ProofInbox.load (observations j.input.env) j.input.path = some files
  source : ModuleGuest.Rejected imp root code count
  cause : ∃ s pre mid, k.calls = pre ++ mid ∧
    Acquired j.seed j.input j.world j.root files (requestState k.caller) s pre imp root ∧
    ModuleFailureExact j.seed imp root code count s k.compiler mid

theorem Machine.module_failure (setup : Machine j w prog x)
    (loaded : ProofInbox.load (observations j.input.env) j.input.path = some files)
    (resolved : Resolved true files imp root) (bad : ModuleGuest.Rejected imp root code count) :
    ∃ final k logs, ModuleRefusal j w prog x final k logs files imp root code count := by
  obtain ⟨_,_,s,l,launch⟩ := setup.prepare
  obtain ⟨z,_,pre,mid,h,front,last⟩ := HostedCompile.earlyModuleExact (wr := j.wr) setup.verified
    scratch setup.mount launch.ready.initial loaded resolved bad
  obtain ⟨_,_,run⟩ := l.reject setup launch h
  exact ⟨_,discard s z (pre ++ mid),_,run.history setup,loaded,bad,_,pre,mid,rfl,front,last⟩

/-- Project the actual rejected normalizer occurrence, not the sparse
witness used to construct its input. The three guest words are still
visible to the driver after the compiler returns. -/
theorem ModuleRefusal.physical (h : ModuleRefusal j w prog x final k logs files imp root code count) :
    k.result 75 = 27 + code ∧ k.result (16777216 + 524286) = code ∧
    k.result (16777216 + 524287) = 0 ∧ k.result (16777216 + 524285) = count ∧
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256, ∃ start a b pre mid,
      k.calls = pre ++ mid ∧ pre.filterMap HostedCompile.fetch =
        HostedCompile.Resolve.names j.input.path j.root.dir files ∧
      EarlyFiles j.seed f j.fuel j.input j.world start a returnIP b k.calls ∧
      ModuleReturn j.seed e.host j.fuel j.input j.world start a returnIP b pre mid imp root code count := by
  obtain ⟨_,pre,mid,split,front,last⟩ := h.cause
  obtain ⟨d,e,f,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,reads,normalizer⟩ := h.chain
  exact ⟨last.diagnostic,last.status,last.size,last.count,d,e,f,_,_,_,pre,mid,split,
    front.calls.observed,reads,normalizer split h.source last⟩

end FormLang.Stage2.LinuxStart
