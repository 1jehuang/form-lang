import FormLang.Stage2.HostedCompileModuleTotal
import FormLang.Stage2.LinuxStartMeasured
import FormLang.Stage2.LinuxStartNormalizeMeasure

/-! Complete source acquisition and slot-16 decision on the Linux prefix.
The slot always returns here. The bound is a property of that execution,
not a timeout built into the executable. Logs model permitted successful
writes, not a guarantee of terminal delivery. -/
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

/-- Read the files from the actual root and sibling trace. No files or
plan fields in the build record are used to find the sections. -/
theorem loaded_resolves (h : load (observations j.input.env) j.input.path = some files) :
    ∃ imp root, Resolved true files imp root := by
  obtain ⟨_,_,_,walk⟩ := ProofInbox.load_iff.mp h
  exact (walk.result rfl).1

theorem NormalizerCall.complete {seed : Bytes} {f : Deep w 248} {site target : Nat} {sender entered : State}
    (call : NormalizerCall seed f imp root site sender target entered)
    (m : Normalize.Measured seed files imp root r) :
    ∃ last, Steps seed w.env target entered returnIP last r.count ∧
      Same (view f.window last).mem (view r.window r.final).mem ∧
      ModuleGuest.NativeSplit seed f.window files entered last ∧
      ∀ limit, (∃ q v, q ≤ limit ∧ Steps seed w.env target entered returnIP v q) ↔
        r.count ≤ limit := by
  obtain ⟨_,last,run,same⟩ := call.of_invoke m.at_count
  have ok := call.start.verified
  obtain ⟨v,split⟩ := ModuleGuest.verified_split ok call.start.toEntry m.resolved call.input
  obtain ⟨_,actual,_⟩ := split.fetched
  have real := run
  rw [←HostPort.Invoke.same_env f] at real
  have eq := (actual.endpoint ok call.slot real (.inl rfl)).2
  subst v
  refine ⟨last,run,same,split,?_⟩
  intro limit
  rw [←call.invoke_iff,m.total]
  split <;> rename_i cond <;> simp [cond]

/-- Prefix and isolated evaluator have one common count. The actual
slot entry satisfies the complete native splitter theorem as well. -/
theorem Normalizer.complete (h : Normalizer j w prog x files imp root)
    (m : Normalize.Measured j.seed files imp root r) :
    ∃ y z s, ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 248,
    ∃ pc a ip caller start b n u es reset site sender target entered last,
      Loaded j w prog x y z ∧ Launch j (initial w z) s ∧
      Driver.Start j.seed d z pc a ∧
      Steps j.seed d.host.env pc a (ip+31) caller n ∧
      HostCall j.seed e 23 (requestState s).mem ip caller start b ∧
      HostedCompile.Resolve.Acquired j.seed j.input j.world j.root files (requestState s) u es imp root ∧
      HostedProof.Reset reset ∧
      thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender (es ++ [reset]) ∧
      Reads {j with files := files} e.host start b (site+31) sender (es ++ [reset]) ∧
      NormalizerCall j.seed f imp root site sender target entered ∧
      Steps j.seed e.host.env target entered returnIP last r.count ∧
      Same (view f.window last).mem (view r.window r.final).mem ∧
      ModuleGuest.NativeSplit j.seed f.window files entered last ∧
      ∀ limit, (∃ q v, q ≤ limit ∧ Steps j.seed e.host.env target entered returnIP v q) ↔
        r.count ≤ limit := by
  have chain := h.chain
  revert chain
  repeat (apply Exists.imp; intro)
  intro prefixRun
  obtain ⟨l,launch,driver,toCall,compiler,front,rst,path,reads,call⟩ := prefixRun
  obtain ⟨last,run⟩ := call.complete m
  exact ⟨last,l,launch,driver,toCall,compiler,front,rst,path,reads,call,run⟩

/-- No unmeasured or malformed family is left over: for any loaded
closure the absence of a plan is equivalent to a *physical* measured
refusal. The successful-load hypothesis fixes the closure, not its plan. -/
theorem Machine.no_plan (setup : Machine j w prog x)
    (loaded : ProofInbox.load (observations j.input.env) j.input.path = some files)
    (measured : Normalize.Measured j.seed files imp root r) :
    ProofGate.plan true files = none ↔
      ∃ final k logs, MeasuredRefusal j w prog x final k logs files imp root r.count r := by
  rw [←setup.measured_failure,and_iff_right loaded,and_iff_right measured.resolved,
    and_iff_right measured.at_count]
  exact measured.split.refuse

/-- In particular, the default guard can only see 5 on this domain. -/
theorem MeasuredRefusal.exact (h : MeasuredRefusal j w prog x final k logs files imp root limit r)
    (setup : Machine j w prog x) :
    let code := (view r.window r.final).mem 524286
    1 ≤ code ∧ code ≤ 5 ∧ k.result 75 = 27 + code ∧ k.result (16777216+524287) = 0 ∧
    logs.map HostPort.Log.text = [errorBytes (27 + code),[10]] := by
  obtain ⟨_,_,_,_,front,last⟩ := h.cause
  obtain ⟨q,m⟩ := Normalize.total setup.verified front.resolved
  obtain ⟨rfl,_⟩ := m.eq last.eval
  obtain ⟨none,id,text,_⟩ := h.reported
  obtain ⟨lo,hi,zero,diagnostic⟩ := m.exact_stop none
  rw [diagnostic] at text
  exact ⟨lo,hi,id.trans diagnostic,last.size.trans zero,text⟩

end FormLang.Stage2.LinuxStart
