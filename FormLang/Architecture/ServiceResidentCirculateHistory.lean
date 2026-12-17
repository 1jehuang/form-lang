import FormLang.Architecture.ServiceResidentCirculateChain
import FormLang.Architecture.ServiceResidentCirculateDebit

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

private theorem atHead (p : Attempt ram origin h f u w n s es row) :
    History n s [] n row.report.before ∧
    Sys.KServiceSession.Step row.report.before row.entry.frame row.entry.response row.report.after := by
  rw [p.source]
  exact ⟨.nil _ _, p.ledger.1⟩

private theorem prependEntry (p : Attempt ram origin h f u w n s es row)
    {entries : List Entry} (tail : History (n+1) row.report.after entries m t) :
    History n s (row.entry :: entries) m t := by
  have eq : row.entry = ⟨row.entry.frame, n+1, row.entry.response,
      row.report.after row.entry.frame.owner⟩ := by
    rw [← p.number, ← p.ledger.2]
  rw [eq]
  exact .cons p.ledger.1 tail

/-- The selected publication starts at the bank reached by exactly its predecessors. -/
theorem Chain.atBank (p : Chain ram origin h f u w n s es first x io rows out)
    {i : Nat} (ix : rows[i]? = some row) :
    History n s (es.take i) (n+i) row.report.before ∧
    Sys.KServiceSession.Step row.report.before row.entry.frame row.entry.response row.report.after := by
  induction p generalizing i with
  | done | full => simp at ix
  | refused a _ =>
    cases i with
    | zero => cases Option.some.inj ix; exact atHead a
    | succ => simp at ix
  | more a _ ih =>
    cases i with
    | zero => cases Option.some.inj ix; exact atHead a
    | succ i =>
      obtain ⟨hist, step⟩ := ih (i := i) ix
      rw [List.take_succ_cons, Nat.add_comm i 1, ← Nat.add_assoc]
      exact ⟨prependEntry a hist, step⟩

#print axioms Chain.atBank

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
