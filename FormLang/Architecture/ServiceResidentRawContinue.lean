import FormLang.Architecture.ServiceResidentRawRun

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem advances {status i ops cap j pass xs}
    (m : ResidentPoll.Meter status i ops cap j pass xs) : i ≤ j := by
  obtain ⟨_, _, _, eq, _⟩ := Abort.cost m.run
  omega

private theorem count_bound {ram x f h input output bs rs es s y k}
    (p : Online ram x f h input output bs rs es s y k) : s.count ≤ 16 * bs.length := by
  induction p with
  | start => simp [Header.start]
  | @next _ _ bs _ _ u _ _ b _ _ _ _ turn ih =>
    have sub : (b.packets.map Prod.fst).Sublist (List.range 16) := by
      rw [turn.valid.ids]
      exact List.filter_sublist
    have width : (play u b).entries.length = b.packets.length := by
      simpa [Batch.submitted] using turn.valid.permutation.length_eq
    have bound : b.packets.length ≤ 16 := by simpa using sub.length_le
    rw [(play_history u b).numbers.1, width, List.length_append, List.length_singleton]
    omega

private theorem extendPrefix {ram x f h status d limit} {bs es s y k i front}
    (c : ResidentPoll.Cursor ram x f h status bs es s y k i front) (eq : Boundary h bs s front)
    (rx : Follows d 0 front) (left : Nat) (count : bs.length + left = limit)
    (fits : s.count + 16*left < 2^64) :
    ∃ j ys tag, Receipt ram x f status d limit j (front ++ ys) tag ∧ i ≤ j := by
  induction left generalizing bs es s y k i front with
  | zero =>
    refine ⟨i, [], .online, ?_, Nat.le_refl i⟩
    rw [List.append_nil]
    exact ⟨rx, .online count c eq⟩
  | succ n ih =>
    obtain ⟨_, _, _, p, _⟩ := c.online
    have more : bs.length < limit := by omega
    rcases step p status d i (0 + (Traffic.stream false front).length) (by omega) with
      idle | ⟨j,xs,read,bad⟩ | ⟨j,read,m⟩ | ⟨b,j,ok,read,m⟩
    · refine ⟨i, [], .waiting, ?_, Nat.le_refl i⟩
      rw [List.append_nil]
      exact ⟨rx, .waiting more c eq idle⟩
    · refine ⟨j, xs, _, ⟨rx.append read, .failed more c eq bad⟩, ?_⟩
      obtain ⟨_, _, _, _, m, _⟩ := bad
      exact advances m
    · refine ⟨j, Abort.drain s, .stopped, ⟨rx.append read, ?_⟩, advances m⟩
      rw [← eq.close]
      exact .stopped more (c.finish eq.close m)
    · obtain ⟨_, _, _, _, _, next⟩ := c.next ok m
      obtain ⟨v, ys, tag, r, le⟩ := ih next (eq.next b) (rx.append read) (by simp; omega) (room ok fits)
      rw [List.append_assoc] at r
      exact ⟨v, _, tag, r, Nat.le_trans (advances m) le⟩

/-- Extend projected effects from the certified online boundary, preserving
both the prefix and the order of completed status reads. -/
theorem Receipt.more {ram x f status d limit j xs}
    (r : Receipt ram x f status d limit j xs .online) (next : Nat)
    (ge : limit ≤ next) (room : 16*next < 2^64) :
    ∃ k ys tag, Receipt ram x f status d next k (xs ++ ys) tag ∧ j ≤ k := by
  cases r.result with
  | online endAt c eq =>
    obtain ⟨_, _, _, p, _⟩ := c.online
    have bound := count_bound p
    exact extendPrefix c eq r.input (next - limit) (by omega) (by omega)

#print axioms Receipt.more
end FormLang.Architecture.ServiceResident.Raw
