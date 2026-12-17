import FormLang.Architecture.ServiceResidentTransmitOutcome

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Every cut of the fixed resident projection replays from consumed statuses alone. -/
theorem Outcome.cut {v st i out j ok ops t k u} (a : Outcome v st i out j ok ops t)
    (h : run st k (initial v i out) = some u) :
    k ≤ bill st i j ok ops.length ∧ i ≤ u.reads ∧ u.reads ≤ j ∧
    (∃ n, n ≤ ops.length ∧ u.sent = out ++ (Answer.record v).take n) ∧
    (∀ st' : Status, (∀ m, i ≤ m → m < u.reads → st' m = st m) →
      run st' k (initial v i out) = some u) ∧
    Trail st k (initial v i out) u ∧ Trail st (bill st i j ok ops.length-k) u t := by
  obtain ⟨bound, _, split⟩ := a.first k
  obtain ⟨pre, post⟩ := split u h
  obtain ⟨lo, ⟨x, hx⟩, replay⟩ := pre.causal
  obtain ⟨hi, ⟨y, hy⟩, _⟩ := post.causal
  refine ⟨bound.mp (by rw [h]; exact nofun), lo, by rw [a.reads] at hi; exact hi, ?_,
    fun st' agree => (replay st' agree).run, pre, post⟩
  change u.sent = out ++ x at hx
  rw [a.wire, hx, List.append_assoc] at hy
  have eq := List.append_cancel_left hy
  have len := congrArg List.length eq
  simp only [List.length_take, List.length_append] at len
  have le : x.length ≤ ops.length := by omega
  refine ⟨x.length, le, ?_⟩
  have take := congrArg (List.take x.length) eq
  rw [List.take_take, Nat.min_eq_left le, List.take_left] at take
  rw [take, hx]

#print axioms Outcome.cut
end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
