import FormLang.Architecture.ServiceResidentCirculateChain

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}
variable {rows : List Row} {row : Row} {out : End}

/-- At intake the CALL has already executed, so compare with the actual start CPU. -/
theorem Selection.cut (p : Selection first x y c) (lt : j < cost first c) :
    ∃ q, Advance.run j (start first x) = some q ∧
      Advance.Keeps (start first x).cpu q.cpu ∧ Advance.Checked q := by
  have cut := Advance.first p.route.path (Or.inr rfl) j
  obtain ⟨q, path⟩ := Option.ne_none_iff_exists'.mp (cut.1.mpr (Nat.le_of_lt lt))
  exact ⟨q, path, p.route.before lt path⟩

theorem Attempt.issue_cut (p : Attempt ram origin h f u w n s es row)
    (ie : Bool) (irq : Mask.Supply) (le : j ≤ Repeat.toll row.sel row.entry) :
    ∃ q, Repeat.drive origin ie u w irq j (.issue row.io (Packet.entry row.sel)) =
      some (.issue row.io q) ∧ Issue.drive j (Packet.entry row.sel) = some q ∧
      ∀ v, Issue.Away row.entry.frame.owner v → q.cpu.m.mem v = row.sel.m.mem v := by
  obtain ⟨g, hit⟩ := p.scan.hit
  rw [p.owner] at hit
  have paid := p.job.settled.issue
  have parsed := paid.parsed
  have front := Repeat.packet parsed.result.path origin ie u w irq row.io
  rw [parsed.price, parsed.dest] at front
  have back := Repeat.decision paid.path origin ie u w irq row.io
  have exit := Issue.terminal (Issue.choice row.sel row.entry)
  have ne : Issue.target (Issue.choice row.sel row.entry) ≠ 0x11e77c := by
    unfold Issue.exit at exit
    omega
  rw [show Repeat.branch row.io ⟨Issue.target (Issue.choice row.sel row.entry),_⟩ = _ from
    ite_eq_right ne] at back
  obtain ⟨q, run, path⟩ := Repeat.issue_prefix (Repeat.link front back) j le
  exact ⟨q, run, path, Repeat.issue_frame paid hit path⟩

#print axioms Selection.cut
#print axioms Attempt.issue_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
