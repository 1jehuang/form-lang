import FormLang.Architecture.ServiceResidentTransmitTimeline
import FormLang.Architecture.ServiceResidentEnrollInput

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem cut {st i j a b} (w : Traffic.Walk st i (a ++ b) j true (a ++ b)) :
    ∃ k, Traffic.Walk st i a k true a ∧ Traffic.Walk st k b j true b := by
  rcases Enroll.partition w with ⟨bad, _⟩ | ⟨k, zs, front, rest, eq⟩
  · contradiction
  · cases List.append_cancel_left eq
    exact ⟨k, front, rest⟩

private theorem progress {st i j ops} (w : Traffic.Walk st i ops j true ops) : i ≤ j := by
  obtain ⟨_, _, _, eq, _⟩ := ServiceResident.Abort.cost w
  omega

private theorem extract {nonce st j ops es all} (l : Layout nonce ops es)
    {pre i} (p : Traffic.Walk st 0 pre i true pre) (w : Traffic.Walk st i ops j true ops)
    (eq : all = pre ++ ops) : ∃ slots, Timed nonce st j all i es slots := by
  induction l generalizing pre i with
  | stop => exact ⟨[], .nil (progress w)⟩
  | skip front _ ih =>
    obtain ⟨k, a, b⟩ := cut w
    obtain ⟨slots, t⟩ := ih (p.append a) b (by rw [List.append_assoc, eq])
    refine ⟨slots, ?_⟩
    cases t with
    | nil h => exact .nil (Nat.le_trans (progress a) h)
    | cons h v tail => exact .cons (Nat.le_trans (progress a) h) v tail
  | @row e rest es _ ih =>
    obtain ⟨k, tx, later⟩ := cut w
    obtain ⟨m, ack, post⟩ := cut later
    let a : Slot := ⟨pre, i, k, m⟩
    have split : all = a.ops nonce e ++ rest := by simp only [a, Slot.ops, List.append_assoc, eq]
    obtain ⟨slots, t⟩ := ih ((p.append tx).append ack) post split
    exact ⟨a :: slots, .cons (Nat.le_refl i) ⟨p, tx, ack, rest, split, post⟩ t⟩

theorem timed {nonce st j ops es} (l : Layout nonce ops es)
    (w : Traffic.Walk st 0 ops j true ops) : ∃ slots, Timed nonce st j ops 0 es slots :=
  extract l (.done _) w rfl

#print axioms timed

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
