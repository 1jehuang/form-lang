import FormLang.Architecture.ServiceResidentEchoRows
import FormLang.Architecture.ServiceResidentEchoEnabled
import FormLang.Architecture.ServiceResidentEchoInput
import FormLang.Architecture.ServiceResidentEchoOrder

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)

private theorem validAt {nonce st j ops i es slots} {m : Nat} {a}
    (w : Transmit.Timed nonce st j ops i es slots) (left : slots[m]? = some a) :
    ∃ e, a.Valid nonce st j ops e := by
  induction w generalizing m with
  | nil => simp at left
  | cons _ v _ ih =>
    cases m with
    | zero => cases Option.some.inj left; exact ⟨_, v⟩
    | succ m => exact ih (m := m) left

private theorem earlier {st x y i j ops}
    (a : Traffic.Walk st 0 x i true x) (b : Traffic.Walk st 0 y j true y)
    (px : x <+: ops) (py : y <+: ops) (le : i ≤ j) : x <+: y := by
  rcases List.prefix_or_prefix_of_prefix px py with h | ⟨r, rfl⟩
  · exact h
  rcases Enroll.partition a with ⟨bad, _⟩ | ⟨k, zs, front, tail, eq⟩
  · contradiction
  have jk := (b.unique front).1
  have size := congrArg List.length (List.append_cancel_left eq)
  obtain ⟨_, _, _, _, _, bound⟩ := ServiceResident.Abort.cost tail
  have empty : r.length = 0 := by omega
  simp [List.eq_nil_of_length_eq_zero empty]

theorem disjoint {nonce st j ops i es slots} {m n : Nat} {a b}
    (w : Transmit.Timed nonce st j ops i es slots) (lt : m < n)
    (left : slots[m]? = some a) (right : slots[n]? = some b) :
    a.afterACK ≤ b.first ∧ cursor a+17 ≤ cursor b ∧ a.out.length+35 ≤ b.out.length := by
  have le := w.ordered lt left right
  obtain ⟨e, va⟩ := validAt w left
  obtain ⟨f, vb⟩ := validAt w right
  obtain ⟨r, hr, _⟩ := va.post
  obtain ⟨s, hs, _⟩ := vb.post
  have px : a.ops nonce e <+: ops := ⟨r, hr.symm⟩
  have py : b.before <+: ops := by
    rw [hs, Transmit.Slot.ops, List.append_assoc, List.append_assoc]
    exact List.prefix_append _ _
  obtain ⟨rest, cut⟩ := earlier ((va.pre.append va.tx).append va.ack) vb.pre px py le
  refine ⟨le, ?_⟩
  unfold cursor Transmit.Slot.out
  rw [← cut]
  simp [Traffic.stream_append, Traffic.send_stream, Traffic.receive_stream,
    (e.length nonce).1, (e.length nonce).2]

#print axioms disjoint
end FormLang.Architecture.ServiceResidentWitnessElf.Echo
