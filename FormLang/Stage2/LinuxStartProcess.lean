import FormLang.Stage2.LinuxStartHistory

/-!
# Normal Linux process, including a missing proof measurement

This is an existence result from the Linux entry contract, not a totality
claim for the kernel or the hardware. The modeled log writes can succeed.
The outcome of every attempted publication is quantified over the storage
contract, not assumed successful. A missing measurement gives a physical
prefix ending at the actual proof call, never a fabricated process exit.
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

open HostedDriver (publicResult)
open HostedFile.Install (OS)
open ProofInbox (regular)
open ProofGate (receiptAny)

/-- A nonzero exit alone is not a compiler decision. Include both the
unsubmitted and the checked-but-not-installed cases. -/
inductive Decision (j : Build) (k : Transfer) (logs : List Event) (status : Nat) : Prop where
  | refused : k.result 75 ≠ 0 → status = 1 → k.packets = [] →
      (∀ e ∈ k.issued ++ logs, e.command ≠ 20) →
      (HostedCompile.Denied j.files ∨ ∃ pre ev snap file, Decided j k pre ev snap file ∧
        FirstFault j.plan ev.before (ports j.seed j.fuel)) → Decision j k logs status
  | submitted {pre : List Event} {ev : Event} {snap : TermQuote.Snapshot} {file : Bytes} : Submission.{v} j k pre ev snap file →
      (∀ {dir device}, OS dir j.target file j.wr device →
        let result := publicResult dir j.target file j.wr device
        let entry := HostPath.key j.target.name
        (status = 0 ∧ result.1 = true ∧ result.2 entry = some file ∧ device.contents = file) ∨
        (status = 1 ∧ result.1 = false ∧ result.2 entry = dir entry)) → Decision j k logs status

/-- One execution, including the syscall instruction and its inputs, the
mapped return code and the complete outer command order. -/
structure Completed (j : Build) (w : Window) (prog : Bytes) (x final : State) (k : Transfer)
    (logs : List Event) : Prop where
  command : Command j w prog x final k logs
  history : History.{v} j w prog x final k logs
  exit : LinuxExec.fetch j.seed 0x177 = some .syscall ∧ final.reg .rax = 60 ∧
    (final.reg .rsp).toNat = w.sp ∧ (view w final).mem 64 = (final.reg .rdi).toNat
  success : (final.reg .rdi).toNat = 0 ↔ k.result 75 = 0 ∧ k.reply 50005 = 1
  order : (k.issued ++ logs).map Event.command = 23 :: (if k.result 75 = 0 then [20] else []) ++
    List.replicate logs.length (if k.Passed then 2 else 3)
  decision : Decision.{v} j k logs (final.reg .rdi).toNat

theorem Command.classify (run : Command j w prog x final k logs) (setup : Setup j w prog x) :
    Completed.{v} j w prog x final k logs := by
  obtain ⟨_,_,_,_,_,_,_,_,c,_⟩ := run.chain
  obtain ⟨fetch,syscall,status,sp⟩ := run.exit
  refine ⟨run,run.history setup,⟨fetch,syscall,sp,run.status⟩,run.success,c.commands,?_⟩
  by_cases yes : k.result 75 = 0
  · obtain ⟨_,_,_,_,sub⟩ := run.submit.{v} setup.origin yes
    refine .submitted sub ?_
    intro dir device os
    obtain ⟨installed,entry,_,bytes⟩ := sub.projection run os
    by_cases good : (final.reg .rdi).toNat = 0
    · exact .inl ⟨good,installed.mpr good,entry.trans (ite_eq_left good),bytes good⟩
    have bad : ¬k.Passed := mt run.success.mpr good
    exact .inr ⟨status.trans (ite_eq_right bad),Bool.eq_false_iff.mpr (mt installed.mp good),
      entry.trans (ite_eq_right good)⟩
  obtain ⟨one,empty,no,why⟩ := run.refused setup.origin yes
  exact .refused yes one empty no why

/-- No initial guest registers, observed host transcript, proof result,
output bytes, exit, or successful file operation are premises. -/
theorem Setup.process (setup : Setup j w prog x) :
    Incomplete j w prog x ∨ ∃ final k logs, Completed.{v} j w prog x final k logs := by
  obtain ⟨_,_,loaded⟩ := setup.load
  rcases loaded.outcome setup with gap | ⟨_,_,_,run⟩
  · exact .inl (loaded.incomplete setup gap)
  exact .inr ⟨_,_,_,run.classify setup⟩

/-- Read the ordinary destination in the post-state. The public name need
not have been absent and no candidate is an input to this theorem. -/
theorem Completed.installed (run : Completed.{v} j w prog x final k logs)
    (exit : (final.reg .rdi).toNat = 0) :
    ∃ pre ev snap file, Submission.{v} j k pre ev snap file ∧
      ∀ {dir device}, OS dir j.target file j.wr device →
        let result := publicResult dir j.target file j.wr device
        result.2 (HostPath.key j.target.name) = some file ∧ device.contents = file ∧
        receiptAny j.seed (regular j.world) j.input.path (transcript j ev) file = true ∧ Cold j ev file := by
  cases run.decision with
  | refused _ one => omega
  | submitted sub effect =>
    refine ⟨_,_,_,_,sub,?_⟩
    intro dir device os
    rcases effect os with ⟨_,_,entry,bytes⟩ | ⟨one,_⟩
    · exact ⟨entry,bytes,sub.mounted,sub.cold⟩
    omega

end FormLang.Stage2.LinuxStart
