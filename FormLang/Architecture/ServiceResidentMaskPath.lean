import FormLang.Architecture.ServiceResidentMaskCycle

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

theorem follow_add (st d : Status) (f : Supply) (n k : Nat) (s : S) :
    follow st d f (n+k) s = (follow st d f n s).bind (follow st d f k) := by
  induction n generalizing s with
  | zero => rw [Nat.zero_add, follow]; rfl
  | succ n ih =>
    rw [Nat.succ_add, follow, follow]
    cases advance st d f s with
    | none => rfl
    | some t => exact ih t

private theorem cpu_follow {st d n s t} (h : Trail st d n s t) (f : Supply) :
    follow st d f n s = some t := by
  induction n generalizing s with
  | zero => rw [follow, show s = t from h]
  | succ n ih =>
    obtain ⟨_, u, hu, rest⟩ := h
    have away : s.pc ≠ 0x1005f9 := by
      intro idle
      unfold step at hu
      rw [ite_eq_left (show stopped s.pc from Or.inl idle)] at hu
      contradiction
    rw [follow, advance, ite_eq_right away, hu]
    exact ih rest

theorem Path.run {st d f n s t} (p : Path st d f n s t) : follow st d f n s = some t := by
  induction p with
  | cpu h => exact cpu_follow h f
  | irq idle _ _ _ _ _ wake => rw [follow, advance, ite_eq_left idle, wake]; rfl
  | join _ _ left right => rw [follow_add, left]; exact right

theorem Path.cut {st d f n s t} (p : Path st d f n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Path st d f k s v ∧ Path st d f (n-k) v t := by
  induction p generalizing k with
  | cpu h =>
    obtain ⟨v, a, b⟩ := h.cut k le
    exact ⟨v, .cpu a, .cpu b⟩
  | @irq s t pc sp reads mode mem offered wake =>
    have h : Path st d f 1 s t := .irq pc sp reads mode mem offered wake
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · exact ⟨s, .cpu rfl, h⟩
    · have eq : k = 1 := by omega
      subst k
      exact ⟨t, h, .cpu rfl⟩
  | @join n s u m t a b left right =>
    by_cases early : k ≤ n
    · obtain ⟨v, x, y⟩ := left k early
      rw [show n+m-k = (n-k)+m by omega]
      exact ⟨v, x, .join y b⟩
    · obtain ⟨v, x, y⟩ := right (k-n) (by omega)
      have front := a.join x
      rw [show n+(k-n) = k by omega] at front
      rw [show n+m-k = m-(k-n) by omega]
      exact ⟨v, front, y⟩

#print axioms follow_add
#print axioms Path.run
#print axioms Path.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
