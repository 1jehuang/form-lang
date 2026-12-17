import FormLang.Stage2.LinuxStartSource
import FormLang.Stage2.LinuxStartLimited

/-!
# Normalization inside the ordinary Linux process

The reached event is selected by the acquisition split, not just its
command number. Counts below count top-level calls of the compiler. The
positive instruction count of the slot itself comes from the same reset,
dispatch, mapped return and resumed caller in each occurrence. A pending
proof request has not yet retired a service action in this trace.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP view Steps)
open HostPort (Window Deep Event)
open HostedDriver (Build Transfer Launch requestState errorBytes)
open HostedCompile hiding Event
open ProofInbox (observations load)
open ProofImports (Resolved)
open ProofGate (Files)
open ProofJobs (Cells)
open ProofDriver (Invocation Same)
open ProofDriver.Budget (invoke)

variable {j : Build} {w : Window} {prog : Bytes} {x final : State} {k : Transfer} {logs : List Event}
  {files : Files} {imp root : Cells} {limit : Nat} {r : Invocation}

universe v

abbrev Measurement (j : Build) := Normalize.Measured j.seed j.files
  j.plan.source.sections.1 j.plan.source.sections.2

theorem Setup.measured (h : Setup j w prog x) : ∃ r, Measurement j r := by
  apply Normalize.total h.origin.verified
  obtain ⟨res,plan⟩ := h.origin.source
  rw [plan.parsed.exact]; exact res

/-- An unsuccessful acquisition never ran slot 16. Even the last command
of a guarded sibling request is accounted for. -/
theorem LoadRefusal.before_normalizer (h : LoadRefusal j w prog x final k logs) :
    (k.calls.map Event.command).count 16 = 0 := by
  have stop := h.cause
  generalize k.calls = es at stop ⊢
  cases stop with
  | root _ bad => simp [bad.command]
  | resolver h =>
    obtain ⟨_,rounds,eq⟩ := h.commands
    simp [eq,rounds.counts.2.1]
  | sibling _ _ front failed =>
    simp [front.commands.counts.2.1,failed.commands,failed.last.command,List.count_replicate]
  | guard _ _ front failed =>
    rcases failed.last with rfl | ⟨ev,rfl,long⟩
    · simp [front.commands.counts.2.1,failed.commands,List.count_replicate]
    · simp [front.commands.counts.2.1,failed.commands,List.count_replicate,long.command]

theorem MeasuredRefusal.counts (h : MeasuredRefusal j w prog x final k logs files imp root limit r) :
    let ns := k.calls.map Event.command
    ns.count 20 = files.length ∧ ns.count 16 = 1 ∧ ns.count 21 = 0 := by
  obtain ⟨_,_,_,split,front,last⟩ := h.cause
  obtain ⟨_,rounds,cmds⟩ := front.commands
  obtain ⟨length,no,none,_⟩ := rounds.counts
  simp [split,cmds,last.commands,length,no,none]

/-- Keep the whole prefix from Linux entry to the unmeasured proof call.
The measured normalizer and every ordered read belong to that prefix. -/
theorem Incomplete.occurrence (gap : Incomplete j w prog x) (m : Measurement j r) :
    ∃ y z s u es, Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
      PendingAudit j.seed j.fuel j.input j.world j.root j.files j.plan (requestState s) u es ∧
      ProofDriver.Budget.Incomplete j.seed j.fuel (sent u) ∧
      ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
      ∃ pc a ip caller start b n site sender target entered,
        Driver.Start j.seed d z pc a ∧ Steps j.seed d.host.env pc a (ip+31) caller n ∧
        HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
        thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender es ∧
        Reads j e.host start b (site+31) sender es ∧
        Occurrence j.seed e.host j.fuel j.input j.world start b (site+31) sender es j.root j.files
          j.plan (requestState s) r true ∧
        HostCall j.seed f 21 (sent u) site sender target entered ∧
        (es.map Event.command).count 16 = 1 ∧ (es.map Event.command).count 21 = 0 ∧
        ∃ i guest staged addr cpu, ProofGate.Port.FirstCall j.seed f.host j.fuel entered
          (sent u) target i guest staged addr cpu := by
  obtain ⟨_,_,_,_,_,l,launch,pending,bad,physical⟩ := gap.cut
  obtain ⟨d,e,f,_,_,_,_,_,_,_,_,_,_,_,init,steps,compile,inner,call,first⟩ := physical.chain
  have h := pending.occurrence m inner
  exact ⟨_,_,_,_,_,l,launch,pending,bad,d,e,f,_,_,_,_,_,_,_,_,_,_,_,init,steps,compile,inner,
    LinuxStart.reads f pending.sources (pending_observations pending) inner,h,call,
    h.counts.2.1,h.counts.2.2 rfl,first⟩

/-- The cut is in the nested run that returns to the actual driver. In
the judged case the proof link uses the same launch, return and slots. -/
theorem Completed.occurrence (run : Completed.{v} j w prog x final k logs) (m : Measurement j r) :
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ ip u v start a b,
      HostPort.Nested.Run j.seed e k.compile ip u v (fun _ => Service j.seed j.fuel j.input j.world)
        (implementation j.seed e.host j.fuel j.input j.world) k.calls start a b ∧
      HostPort.Returned e.host a k.compiler b ∧ Reads j e.host start a returnIP b k.calls ∧
      Occurrence j.seed e.host j.fuel j.input j.world start a returnIP b k.calls j.root j.files
        j.plan (requestState k.caller) r false ∧
      (k.calls.map Event.command).count 16 = 1 ∧
      ∀ pre ev snap file, Decided j k pre ev snap file →
        Link.{v} j.seed e.host j.fuel j.input j.world j.files j.plan snap start a b pre ev k.compiler := by
  obtain ⟨d,e,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,call,back,ordered,occ,link⟩ := run.history.chain
  have h := occ _ m
  exact ⟨d,e,_,_,_,_,_,_,call,back,ordered,h,h.counts.2.1,link⟩

end FormLang.Stage2.LinuxStart
