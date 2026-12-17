import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateFrame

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

theorem Attempt.ledger (p : Attempt ram origin h f u w n s es row) :
    Sys.KServiceSession.Step s row.entry.frame row.entry.response row.report.after ∧
    row.entry.post = row.report.after row.entry.frame.owner := by
  obtain ⟨_, _, delivery⟩ := p.job.settled.projected
  rw [← p.source]
  exact ⟨p.job.settled.post.ledger, delivery.balance⟩

private theorem extend (p : Attempt ram origin h f u w n s es row)
    (tail : History (n+1) row.report.after (rows.map Row.entry) m t) :
    History n s ((row::rows).map Row.entry) m t := by
  have eq : row.entry = ⟨row.entry.frame, n+1, row.entry.response,
      row.report.after row.entry.frame.owner⟩ := by
    rw [← p.number, ← p.ledger.2]
  rw [List.map_cons, eq]
  exact .cons p.ledger.1 tail

/-- Publication incurs the debit even when the final exchange fails. -/
theorem Chain.debits (p : Chain ram origin h f u w n s es first x io rows out) :
    ∃ t, History n s (rows.map Row.entry) (n+rows.length) t ∧
      (∀ i y io, out = .next i y io → Boundary ram origin h (n+rows.length) t [] y ∧
        i < 16 ∧ Scheduler.Table y (Sys.Kernel.rec i) 0) := by
  induction p with
  | done b hi v =>
    refine ⟨_, .nil _ _, ?_⟩
    intro i y io eq
    cases eq
    exact ⟨b.vacant v, hi, v.table⟩
  | full _ _ _ _ _ => exact ⟨_, .nil _ _, fun _ _ _ eq => by cases eq⟩
  | refused a _ => exact ⟨_, extend a (.nil _ _), fun _ _ _ eq => by cases eq⟩
  | more a _ ih =>
    obtain ⟨t, hist, next⟩ := ih
    rw [List.length_cons, Nat.add_comm _ 1, ← Nat.add_assoc]
    exact ⟨t, extend a hist, next⟩

#print axioms Attempt.ledger
#print axioms Chain.debits

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
