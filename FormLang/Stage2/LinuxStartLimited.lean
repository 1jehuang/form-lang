import FormLang.Stage2.LinuxStartBudget
import FormLang.Stage2.ProofBudgetOverrun

/-!
# Undersized audit limits on the original Linux prefix

Cut a completed process inside the first excessive guest, on the actual
nested launch. Its earlier commands are independent of the limit. Both
the guest and the earlier caller states are in the original measured
run. No reply or later command is inferred for the limited prefix, and
the audit is not an implemented timer.
-/
namespace FormLang.Stage2.LinuxStart
open Artifact (Bytes)
open LinuxExec (State returnIP)
open HostPort (Window Deep Event Action)
open HostedDriver (Build Transfer Thread Motion Launch Conclusion requestState service implementation)
open HostedCompile (Enough sent PendingAudit)
open ProofDriver.Budget (audit peak ports)

variable {j : Build} {w : Window} {prog file : Bytes} {x y z final : State} {k : Transfer}
  {logs pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {other : Nat}
universe v

open ProofGate.Port (Physical)

private theorem hostCall {seed : Bytes} {d : Deep w 256} {site start exit : Nat}
    {svc : HostPort.Service} {hist : List Event} {caller u v post a : State}
    (stack : HostPort.Stack w) (act : Action seed w svc hist ev site caller u exit v post)
    (startRun : HostPort.Nested.Start seed d ev site u start a) :
    HostCall seed d ev.command ev.before site caller start a := by
  have eq := act.pushed stack
  subst u
  exact ⟨act.called,startRun.reply⟩

/-- The compiler thread stops at the same proof request with the same input
and compiler events. Overrun supplies the original driver prefix, first
excessive invocation and CPU at the shorter limit. -/
structure Limited (j : Build) (w : Window) (prog : Bytes) (x : State) (k : Transfer)
    (pre : List Event) (ev : Event) (n : Nat) : Prop where
  cut : ∃ y z u, Loaded j w prog x y z ∧ Launch j (initial w z) k.caller ∧
    ev.before = sent u ∧ PendingAudit j.seed n j.input j.world j.root j.files j.plan
      (requestState k.caller) u pre ∧
    ∃ d : Deep w 256, ∃ e : Deep d.host 256, ∃ f : Deep e.host 256,
    ∃ pc a ip caller start b count site sender target entered last events state tr,
      Driver.Start j.seed d z pc a ∧
      LinuxExec.Steps j.seed d.host.env pc a (ip+31) caller count ∧
      HostCall j.seed e 23 (requestState k.caller).mem ip caller start b ∧
      HostedCompile.thread j.seed e.host j.fuel j.input j.world [] start b (site+31) sender pre ∧
      HostedCompile.thread j.seed e.host n j.input j.world [] start b (site+31) sender pre ∧
      HostCall j.seed f 21 ev.before site sender target entered ∧
      ProofGate.Port.Direct j.seed f.host j.fuel entered ev.before state events tr last ∧
      ProofGate.Port.CountOrder j.seed f.host j.fuel entered ev.before events last ∧
      (k.result 75 = 0 ↔ state.mem 12005 = 1) ∧
      ProofGate.Port.Overrun j.seed f.host j.fuel n target entered ev.before events last ∧
      ∃ guest r, Physical j.seed f.host j.fuel entered last events guest r ∧ n < r.count

theorem Limited.incomplete (h : Limited j w prog x k pre ev other) :
    Incomplete {j with fuel := other} w prog x := by
  obtain ⟨y,z,u,load,launch,mem,pending,d,e,f,pc,a,ip,caller,start,b,count,site,sender,target,entered,cut⟩ := h.cut
  refine ⟨y,z,k.caller,u,pre,load.budget other,⟨launch.path,launch.ready,launch.indexed⟩,pending,
    pending.cut.2.2,d,e,f,pc,a,ip,caller,start,b,count,site,sender,target,entered,?_⟩
  obtain ⟨_,_,_,_,run,steps,call,_,short,proof,_,_,_,inside,_⟩ := cut
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,first,_⟩ := inside.shared
  rw [mem] at first
  rw [mem] at proof
  exact ⟨run,steps,call,short,proof,_,_,_,_,_,first⟩

theorem Decided.limited (h : Decided j k pre ev snap file) (run : Completed.{v} j w prog x final k logs)
    (low : other < peak j.seed j.fuel ev.before) : Limited j w prog x k pre ev other := by
  obtain ⟨d,e,y,z,_,pc,a,_,ip,caller,_,_,_,start,b,_,load,c,path,first,act,_,compile,_,_,_,links⟩ := run.history.chain
  have ok := path.launched.verified
  have launched := hostCall d.host_stack act compile.launched
  obtain ⟨u,mem,pending⟩ := h.checked.short ok low
  obtain ⟨site,sender,_,_,_,before,issue,_,f,events,target,entered,last,state,tr,ran,direct,calibration,order,_,_,flag⟩ :=
    (links pre ev snap file h).cut
  have proof := hostCall e.host_stack issue ran.launched
  rw [h.checked.last] at proof
  have short := HostedCompile.thread_retarget (other := other) before ok
    (fun _ hit cmd => (h.checked.prefix_free _ hit cmd).elim)
  have bad := pending.cut.2.2
  rw [← mem] at bad
  have over := (calibration.insufficient ok).mp bad
  have cut := direct.overrun ok h.measured.2 f.host_stack (proof.start ev.before).slot bad
  cases first with
  | silent steps =>
    exact ⟨y,z,u,load,c.hand.launch,mem,pending,d,e,f,pc,a,ip,caller,start,b,_,site,sender,target,
      entered,last,events,state,tr,path.launched,
      steps,launched,before,short,proof,direct,order,flag,cut,over⟩

/-- Either the very same completed execution is available, or the
original prefix to its proof request is available and that completed
execution cannot meet the new measurement. -/
theorem Decided.rebudget (h : Decided j k pre ev snap file) (setup : Setup j w prog x)
    (run : Completed.{v} j w prog x final k logs) (n : Nat) :
    let next := {j with fuel := n}
    (peak j.seed j.fuel ev.before ≤ n ∧ Completed.{v} next w prog x final k logs ∧
      Decided next k pre ev snap file) ∨
    (n < peak j.seed j.fuel ev.before ∧ Limited j w prog x k pre ev n ∧
      Incomplete next w prog x ∧ ¬ Completed.{v} next w prog x final k logs) := by
  have exactRun := h.same_run_iff (other := n) setup run
  rcases Nat.lt_or_ge n (peak j.seed j.fuel ev.before) with low | enough
  · have cut := h.limited run low
    exact .inr ⟨low,cut,cut.incomplete,mt exactRun.mp (Nat.not_le.mpr low)⟩
  exact .inl ⟨enough,exactRun.mpr enough,h.retarget setup.origin.verified enough⟩

end FormLang.Stage2.LinuxStart
