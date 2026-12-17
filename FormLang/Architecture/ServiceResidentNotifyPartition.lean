import FormLang.Architecture.ServiceResidentNotifyTimeline

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)
open Transmit (Slot)
private theorem cut {st i j a b} (w : Traffic.Walk st i (a ++ b) j true (a ++ b)) :
    ∃ k, Traffic.Walk st i a k true a ∧ Traffic.Walk st k b j true b := by
  rcases Enroll.partition w with ⟨bad, _⟩ | ⟨k, zs, front, rest, eq⟩
  · contradiction
  · cases List.append_cancel_left eq
    exact ⟨k, front, rest⟩

private theorem progress {st i j ops} (w : Traffic.Walk st i ops j true ops) : i ≤ j := by
  obtain ⟨_, _, _, eq, _⟩ := ServiceResident.Abort.cost w
  omega

private theorem extract {nonce st j ops es xs all} (l : Layout nonce ops es xs)
    {pre i} (p : Traffic.Walk st 0 pre i true pre) (w : Traffic.Walk st i ops j true ops)
    (eq : all = pre ++ ops) : ∃ slots, Transmit.Timed nonce st j all i es slots ∧ Aligned nonce st j all es xs slots := by
  induction l generalizing pre i with
  | stop => exact ⟨[], .nil (progress w), .nil⟩
  | skip front _ ih =>
    obtain ⟨k, a, b⟩ := cut w
    obtain ⟨slots, t, aligned⟩ := ih (p.append a) b (by rw [List.append_assoc, eq])
    refine ⟨slots, ?_, aligned⟩
    cases t with
    | nil h => exact .nil (Nat.le_trans (progress a) h)
    | cons h v tail => exact .cons (Nat.le_trans (progress a) h) v tail
  | @row x e rest es xs nextOp _ ih =>
    obtain ⟨k, tx, later⟩ := cut w
    obtain ⟨m, ack, post⟩ := cut later
    let a : Slot := ⟨pre, i, k, m⟩
    have split : all = a.ops nonce e ++ rest := by simp only [a, Slot.ops, List.append_assoc, eq]
    obtain ⟨slots, t, aligned⟩ := ih ((p.append tx).append ack) post split
    refine ⟨a :: slots, .cons (Nat.le_refl i) ⟨p, tx, ack, rest, split, post⟩ t, .cons ?_ aligned⟩
    intro zero
    obtain ⟨tail, rfl⟩ := nextOp zero
    obtain ⟨n, send, suffix⟩ := cut post
    exact ⟨n, send, tail, by rw [split, List.append_assoc], suffix⟩

theorem partition {nonce st j ops es xs} (l : Layout nonce ops es xs)
    (w : Traffic.Walk st 0 ops j true ops) : ∃ slots, Transmit.Timed nonce st j ops 0 es slots ∧ Aligned nonce st j ops es xs slots :=
  extract l (.done _) w rfl

#print axioms partition

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
