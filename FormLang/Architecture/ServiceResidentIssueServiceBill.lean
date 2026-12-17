import FormLang.Architecture.ServiceResidentIssueTurns
import FormLang.Architecture.ServiceResidentIssueInvoice

namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Backend.X64
open Dispatch.Low (touch)
open Scrub.Low (byte)
open Admission (account bankLayout)
open Gate (S)
open Packet (data Code)
open Sys.KService (Bank)
open Sys.KResident hiding Bytes
open BootByteWalk (Bytes)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KReady.Progress (Call Round Rounds)
open Sys.KReady.Progress (Drain drain_play maskFlag)
open Controller (Live intake load Measured receipts Terminal)
open ServiceResidentCalls (work)
open ServiceResident (billed price)

private theorem traceBill {ram f h origin s x bs rs es z xs ops a k}
    (t : Trace ram f h origin s x bs rs es z xs ops a k) :
    k = (es.map billed).sum ∧ ∀ q ∈ es.filterMap work, q.code.length ≤ 256 := by
  induction t with
  | stop => simp
  | turn first _ ih =>
    rw [List.map_append, List.sum_append, List.filterMap_append, List.forall_mem_append]
    exact ⟨by rw [first.path.steps.billed, ih.1], first.path.steps.invoice.2, ih.2⟩

/-- Service cost in the fixed 64-bit resident projection, not hardware cycles. -/
theorem Completion.priced {ram f h origin x b bs es u z rs xs a k}
    (d : Completion ram f h origin x b bs es u z rs xs a k) (zero : counter x = 0) :
    k = ((es.filterMap work).map price).sum ∧ 4163 * counter z ≤ k ∧
    k ≤ 4164 * counter z + 50 * (es.map Entry.charge).sum ∧ k ≤ 16960 * counter z := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, entries, _, _, cost, first, rest⟩ := d.path
  have tail := traceBill rest.steps
  have total : k = ((es.filterMap work).map price).sum := by
    rw [← ServiceResident.billed_total, entries, List.map_append, List.sum_append, cost,
      first.steps.billed, tail.1]
  have small : ∀ q ∈ es.filterMap work, q.code.length ≤ 256 := by
    rw [entries, List.filterMap_append, List.forall_mem_append]
    exact ⟨first.steps.invoice.2, tail.2⟩
  refine ⟨total, ?_⟩
  rw [total, d.measure.count, zero, Nat.zero_add, ← ServiceResidentCalls.charged]
  exact ServiceResident.subtotal_bounds _ small

#print axioms Completion.priced

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
