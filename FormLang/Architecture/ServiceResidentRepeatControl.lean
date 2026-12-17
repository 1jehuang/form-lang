import FormLang.Architecture.ServiceResidentRepeatReplay
import FormLang.Architecture.ServiceResidentRepeatAudit
import FormLang.Architecture.ServiceResidentRepeatPartialPrice
import FormLang.Architecture.ServiceResidentRepeatPost
import FormLang.Architecture.ServiceResidentIssueAccount
import FormLang.Architecture.ServiceResidentIssuePrice
import FormLang.Architecture.ServiceResidentPacketPriceBound

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header}
variable {i count : Nat} {bank : Bank} {s y v : S}
variable {u w : Status} {b : Batch} {m j k : Nat}
variable {f : Controller.Inputs} {r : Round} {last : XSt} {xs : List XSt}
open Sys.KReady.Progress (probes)

private theorem sizes {P : XSt → Entry → Prop} {es} (p : Packet.Each P es xs) :
    es.length = xs.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

private theorem picked {ram origin f nonce n bank x cs es bad xs a k}
    (p : Blocked ram origin f nonce n bank x cs es bad xs a k) : xs.length < cs.length := by
  induction p with
  | stop => simp
  | hit _ _ _ _ _ ih => exact Nat.succ_lt_succ ih

/-- Fixed 64-bit projected control instructions, excluding refill and service. -/
theorem Replay.control {control service : Nat} (p : Replay ram origin h i count bank y b f r last xs control service)
    (read : Refill.Loaded ram origin h i count bank s u w b j y v) :
    42 + 57*xs.length ≤ control ∧ control ≤ 535 + 150*xs.length ∧
    (Exhausted ram origin h i count bank y b f r last xs control service → control ≤ 298 + 150*xs.length) := by
  have mask : Sys.KReady.Progress.BatchMask b.mask := by
    rw [read.input.2.1]
    exact ⟨read.start.nonempty, read.start.fit⟩
  have drain := p.elim Played.drain Exhausted.drain
  obtain ⟨_, _, _, _, _, _, scans, miss, _⟩ :=
    Sys.KReady.Progress.mask_drain (r := r) read.start.cursor mask drain
  have partialCost (q : Exhausted ram origin h i count bank y b f r last xs control service) :
      42 + 57*xs.length ≤ control ∧ control ≤ 298 + 150*xs.length := by
    have each := q.path.ordered q.keep q.metered
    have size := sizes each
    have packet := Packet.bounds ((play (snapshot i count bank) b).entries.take xs.length)
    have issue := Issue.bounds each
    have cost := q.path.invoice.2
    rw [Scheduler.cost_exact, List.length_take, Nat.min_eq_left (picked q.path)] at cost
    have budget : probes (r.hits.take (xs.length+1)) ≤ 16 := by
      rw [← List.take_append_drop (xs.length+1) r.hits] at scans
      simp only [probes, List.map_append, List.sum_append] at scans ⊢
      omega
    omega
  apply And.imp_right (fun upper => And.intro upper (fun q => (partialCost q).2))
  rcases p with q | q
  · obtain ⟨each, _, cost⟩ := q.path.steps.price
    have size := sizes each
    have packet := Packet.bounds (play (snapshot i count bank) b).entries
    have issue := Issue.bounds each
    have hits := q.post.2.2.2.1
    have entries := (reorder read).2.2
    rw [Scheduler.cost_exact] at cost
    simp only [List.length_append, List.length_cons, List.length_nil, probes,
      List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil] at scans cost
    omega
  · have := partialCost q
    omega

#print axioms Replay.control
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
