import FormLang.Stage2.LinuxStartGap
import FormLang.Stage2.LinuxStartInstall
import FormLang.Stage2.HostedCompileObservations
import FormLang.Stage2.HostedCompileModuleOccurrence

/-!
# One compiler invocation inside the running process

Retain the occurrences, not just the transcript. The driver, compiler,
file and proof service can be cut at their actual dispatch states. On
an incomplete audit the ordered reads already happened, but we expose
neither a fictitious proof reply nor a subsequent driver action.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Stack Deep view Event)
open HostPort.Nested (Isolated)
open HostedDriver (Build Origin Transfer St Conclusion HandOff Blame Motion service implementation depth)

variable {j : Build} {w : Window} {prog : Bytes} {x y z a b final : State}
  {t : St} {k : Transfer} {pc : Nat} {logs : List Event} {d : Deep w 256}

open HostPort (Action)
open HostedDriver (Thread)
open HostedCompile (fetch)
open HostedCompile.Resolve (names)
open ProofGate (FirstFault)
open ProofDriver.Budget (ports)

variable {pre post : List Event} {ev : Event} {file : Bytes} {snap : TermQuote.Snapshot}
universe v


/-- A file call in this mounted compiler invocation must be a read. The
operation, byte count and bytes are recovered from the calling RAM. -/
structure Reads (j : Build) (w : Window) (start : Nat) (a : State) (stop : Nat) (b : State)
    (calls : List Event) : Prop where
  sources : HostedCompile.Sources j.input j.world calls
  order : calls.filterMap fetch = names j.input.path j.root.dir j.files
  physical : ∀ pre ev after, calls = pre ++ ev :: after → ev.command = 20 →
    ∃ d : Deep w 256, ∃ q src ip caller u v post wr f packets,
      HostedCompile.thread j.seed w j.fuel j.input j.world [] start a (ip+31) caller pre ∧
      Action j.seed w (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
        pre ev ip caller u 0x348 v post ∧
      HostedCompile.FileRun j.seed d ev ip u v (HostedFile.Ingress.canonical (j.input.packet q)) wr f packets ∧
      HostedCompile.thread j.seed w j.fuel j.input j.world (pre ++ [ev]) (ip+40) post stop b after ∧
      ev.before 50000 ≤ 2 ∧ fetch ev = some (q,src) ∧
      j.world q = some (j.input.packet q).body ∧ src = Artifact.codes (j.input.packet q).body

theorem reads {start stop : Nat} {calls : List Event} (deep : Deep w 256)
    (success : HostedCompile.Sources j.input j.world calls)
    (ordered : calls.filterMap fetch = names j.input.path j.root.dir j.files)
    (path : HostedCompile.thread j.seed w j.fuel j.input j.world [] start a stop b calls) :
    Reads j w start a stop b calls := by
  refine ⟨success,ordered,?_⟩
  intro pre ev after split cmd
  rw [split] at path success
  exact ⟨deep,HostedCompile.file_at path success cmd deep⟩

/-- The returned processor and the proof verdict belong to the same
compiler call. The exact split allows repeated equal packets. -/
structure History (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  chain : ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ y z t pc a b ip caller u v post start l r,
    Loaded j w prog x y z ∧ Conclusion j (initial w z) k t logs ∧
    Driver.Run j.seed d z final (service k) (implementation j k d.host) (k.issued ++ logs) pc a b t ∧
    Thread j k d.host [] pc a (ip+31) caller [] ∧
    Action j.seed d.host (service k) [] k.compile ip caller u 0x348 v post ∧
    Thread j k d.host [k.compile] (ip+40) post returnIP b (k.rest logs) ∧
    HostPort.Nested.Run j.seed e k.compile ip u v
      (fun _ => HostedCompile.Service j.seed j.fuel j.input j.world)
      (HostedCompile.implementation j.seed e.host j.fuel j.input j.world) k.calls start l r ∧
    HostPort.Returned e.host l k.compiler r ∧
    Reads j e.host start l returnIP r k.calls ∧
    (∀ m, HostedCompile.Normalize.Measured j.seed j.files j.plan.source.sections.1
        j.plan.source.sections.2 m →
      HostedCompile.Occurrence j.seed e.host j.fuel j.input j.world start l returnIP r k.calls
        j.root j.files j.plan (HostedDriver.requestState k.caller) m false) ∧
    ∀ pre ev snap file, Decided j k pre ev snap file →
      HostedCompile.Link.{v} j.seed e.host j.fuel j.input j.world j.files j.plan snap
        start l r pre ev k.compiler

theorem Command.history (run : Command j w prog x final k logs) (setup : Setup j w prog x) :
    History.{v} j w prog x final k logs := by
  obtain ⟨_,_,_,_,_,_,d,load,c,path⟩ := run.chain
  have room : Deep d.host depth := d.host_deep setup.deep
  have e : Deep d.host 256 := room.shorten (by decide)
  have m : Motion j k d.host _ _ _ _ logs := ⟨path.interior,path.returned⟩
  obtain ⟨_,_,_,_,_,before,act,compiled,after⟩ := m.compiler e
  obtain ⟨_,_,_,call,ret⟩ := compiled.ran
  refine ⟨d,e,_,_,_,_,_,_,_,_,_,_,_,_,_,_,load,c,path,before,act,after,
    call,ret,reads (e.host_deep (room.shorten (by decide))) c.hand.compiled.sources
      c.hand.compiled.observations call.interior,
    fun _ m => c.hand.compiled.occurrence m call.interior,?_⟩
  intro pre ev snap file checked
  have interior := call.interior
  rw [checked.calls] at interior
  exact checked.checked.link (e.host_deep (room.shorten (by decide))) interior

theorem pending_observations {s u} (p : HostedCompile.PendingAudit j.seed j.fuel
    j.input j.world j.root j.files j.plan s u pre) :
    pre.filterMap fetch = names j.input.path j.root.dir j.files := by
  obtain ⟨_,_,_,_,_,front,rest,rfl⟩ := p.chain
  obtain ⟨_,built,_⟩ := rest.chain
  rw [List.filterMap_append,front.calls.observed,built.silent,List.append_nil]

/-- The ordered observations are already on the stack that calls slot 21.
No claim about the return from that call occurs here. -/
theorem Incomplete.reads (gap : Incomplete j w prog x) :
    ∃ u calls, ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
      ∃ start b site sender target entered,
        Reads j e.host start b (site+31) sender calls ∧
        HostCall j.seed f 21 (HostedCompile.sent u) site sender target entered ∧
        ProofDriver.Budget.Incomplete j.seed j.fuel (HostedCompile.sent u) := by
  obtain ⟨_,_,_,_,_,_,_,pending,problem,h⟩ := gap.cut
  obtain ⟨d,e,f,_,_,_,_,_,_,_,_,_,_,_,_,_,_,path,call,_⟩ := h.chain
  exact ⟨_,_,d,e,f,_,_,_,_,_,_,LinuxStart.reads f pending.sources (pending_observations pending) path,call,problem⟩

end FormLang.Stage2.LinuxStart
