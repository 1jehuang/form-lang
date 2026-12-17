import FormLang.Architecture.ServiceResidentRenewEnding

namespace FormLang.Architecture.ServiceResidentWitnessElf.Renew
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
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

private theorem extract {nonce st j ops es xs all} (l : Ending nonce ops es xs)
    {pre i} (p : Traffic.Walk st 0 pre i true pre) (w : Traffic.Walk st i ops j true ops)
    (eq : all = pre ++ ops) : ∃ slots, Transmit.Timed nonce st j all i es slots ∧
      Notify.Aligned nonce st j all es xs slots ∧ Ended nonce all es slots := by
  induction l generalizing pre i with
  | last x e =>
    obtain ⟨k, tx, later⟩ := cut w
    obtain ⟨m, ack, post⟩ := cut later
    obtain ⟨n, send, suffix⟩ := cut post
    let a : Slot := ⟨pre, i, k, m⟩
    have split : all = a.ops nonce e ++ (Traffic.advance e.number ++ farewell e.number) := by
      simp only [a, Slot.ops, List.append_assoc, eq]
    have anchor := split.trans (List.append_assoc _ _ _).symm
    exact ⟨[a], .cons (Nat.le_refl i) ⟨p, tx, ack, _, split, post⟩ (.nil (progress post)),
      .cons (fun _ => ⟨n, send, _, anchor, suffix⟩) .nil,
      0, e, a, rfl, rfl, rfl, anchor⟩
  | skip front _ ih =>
    obtain ⟨k, a, b⟩ := cut w
    obtain ⟨slots, t, aligned, ended⟩ := ih (p.append a) b (by rw [List.append_assoc, eq])
    refine ⟨slots, ?_, aligned, ended⟩
    cases t with
    | nil h => exact .nil (Nat.le_trans (progress a) h)
    | cons h v tail => exact .cons (Nat.le_trans (progress a) h) v tail
  | @row x e rest es xs nextOp _ ih =>
    obtain ⟨k, tx, later⟩ := cut w
    obtain ⟨m, ack, post⟩ := cut later
    let a : Slot := ⟨pre, i, k, m⟩
    have split : all = a.ops nonce e ++ rest := by simp only [a, Slot.ops, List.append_assoc, eq]
    obtain ⟨slots, t, aligned, ended⟩ := ih ((p.append tx).append ack) post split
    refine ⟨a :: slots, .cons (Nat.le_refl i) ⟨p, tx, ack, rest, split, post⟩ t, .cons ?_ aligned, ?_⟩
    · intro zero
      obtain ⟨tail, rfl⟩ := nextOp zero
      obtain ⟨n, send, suffix⟩ := cut post
      exact ⟨n, send, tail, by rw [split, List.append_assoc], suffix⟩
    · obtain ⟨r, f, b, he, hb, hd, h⟩ := ended
      exact ⟨r+1, f, b, he, hb, hd, h⟩

theorem Ending.partition {nonce st j ops es xs} (l : Ending nonce ops es xs)
    (w : Traffic.Walk st 0 ops j true ops) : ∃ slots, Transmit.Timed nonce st j ops 0 es slots ∧
      Notify.Aligned nonce st j ops es xs slots ∧ Ended nonce ops es slots :=
  extract l (.done _) w rfl

#print axioms Ending.partition

end FormLang.Architecture.ServiceResidentWitnessElf.Renew
