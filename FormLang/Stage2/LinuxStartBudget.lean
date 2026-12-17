import FormLang.Stage2.LinuxStartProcess
import FormLang.Stage2.HostedCompileBudget

/-!
# A physical Linux decision at every sufficient audit bound

Keep the same final CPU, compiler transfer, output packets and logs.
Only a fresh projection of an already executed proof trace may be needed.
No claim of deterministic Linux scheduling or delivery follows from this
transport. The instruction budget is a proof parameter, not a timeout
implemented by the shipped driver.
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

theorem Setup.budget (h : Setup j w prog x) (n : Nat) : Setup {j with fuel := n} w prog x :=
  ⟨⟨h.origin.verified,h.origin.mount,h.origin.loaded,h.origin.source⟩,h.stack,h.deep,h.isolated,h.args,h.paths⟩

theorem Loaded.budget (h : Loaded j w prog x y z) (n : Nat) : Loaded {j with fuel := n} w prog x y z :=
  ⟨h.argv,h.table⟩

private theorem retarget_thread {start stop : Nat} {es : List Event}
    (path : Thread j k w [] start x stop y es) (enough : Enough j.seed other k.calls) :
    Thread {j with fuel := other} k w [] start x stop y es := by
  apply path.transport
  intro hist item site u last v _ allowed body
  refine ⟨allowed,?_⟩
  cases body with
  | compiler eq run => exact .compiler eq (run.retarget enough)
  | file eq ok run => exact .file eq ok run
  | stdout cmd run => exact .stdout cmd run
  | stderr cmd run => exact .stderr cmd run

theorem Command.enough (h : Command j w prog x final k logs) : Enough j.seed j.fuel k.calls := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := h.chain
  intro ev hit cmd
  cases c.hand.compiled.services ev hit with
  | fresh localCall => exact (localCall.not_proof cmd).elim
  | read r | bad r | malformed _ _ r => have := r.command; omega
  | vector v => have := v.command; omega
  | proof _ checked => exact checked.driver.measured

/-- A stopped compiler avoiding slot 21 can be retargeted even to zero.
For a submitted job, re-use precisely the final command found here. -/
theorem Command.budget (h : Command j w prog x final k logs) (enough : Enough j.seed other k.calls) :
    Command {j with fuel := other} w prog x final k logs := by
  obtain ⟨_,_,_,_,_,_,d,load,c,path⟩ := h.chain
  have launch := c.hand.launch
  have compiled : HostedDriver.Compiled {j with fuel := other} k.caller k.compiler k.calls := by
    have old := c.hand.compiled
    generalize eq : k.calls = calls at old enough ⊢
    cases old with
    | stopped front stop => exact .stopped front stop
    | judged tx => exact .judged (tx.retarget path.launched.verified
        (enough _ (List.mem_append_right _ (.head _)) tx.last))
  refine ⟨_,_,_,_,_,_,d,load.budget other,?_,path.launched,retarget_thread path.interior enough,
    path.returned,path.finish,path.memory,path.sp,path.exit⟩
  exact ⟨⟨⟨launch.path,launch.ready,launch.indexed⟩,compiled,c.hand.issue,c.hand.absent⟩,
    c.tail,c.success,c.failure⟩

theorem Completed.budget_iff (h : Completed.{v} j w prog x final k logs) (setup : Setup j w prog x) :
    Completed.{v} {j with fuel := other} w prog x final k logs ↔ Enough j.seed other k.calls :=
  ⟨fun run => run.command.enough,fun pass => (h.command.budget pass).classify (setup.budget other)⟩

theorem Completed.before_proofs (run : Completed.{v} j w prog x final k logs) (setup : Setup j w prog x)
    (no : ∀ e ∈ k.calls, e.command ≠ 21) (n : Nat) :
    Completed.{v} {j with fuel := n} w prog x final k logs :=
  (run.budget_iff setup).mpr fun e hit cmd => (no e hit cmd).elim

namespace Decided
variable (h : Decided j k pre ev snap file)
include h

theorem measured : audit j.seed j.fuel ev.before = true ∧ ProofDriver.Input ev.before j.plan.emit :=
  h.checked.measured

theorem sufficient (ok : LinuxSeed.verify j.seed = true) :
    Enough j.seed other k.calls ↔ peak j.seed j.fuel ev.before ≤ other := by
  rw [h.calls]; exact h.checked.enough ok

theorem retarget (ok : LinuxSeed.verify j.seed = true) (le : peak j.seed j.fuel ev.before ≤ other) :
    Decided {j with fuel := other} k pre ev snap file :=
  ⟨h.calls,h.checked.retarget ok ((ProofDriver.Budget.audit_exact ok h.measured.2 h.measured.1).mpr le)⟩

/-- A different audit limit admits this very process (not just its status)
exactly when it covers the maximum of the original proof calls. -/
theorem same_run_iff (setup : Setup j w prog x) (run : Completed.{v} j w prog x final k logs) :
    Completed.{v} {j with fuel := other} w prog x final k logs ↔ peak j.seed j.fuel ev.before ≤ other :=
  (run.budget_iff setup).trans (h.sufficient setup.origin.verified)

end Decided

end FormLang.Stage2.LinuxStart
