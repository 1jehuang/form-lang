import FormLang.Architecture.ServicePlatformDoneCuts

/-! Every earlier cut of a UART-only DONE path has a prefix of its writes. -/
namespace FormLang.Architecture.ServicePlatformDoneMonotone
open BootSerialReturn (S Uart)
open ServicePlatformDoneStep
open ServicePortLog (writes)

private theorem step_log {lsr a b} (h : step lsr a = some b) :
    ∃ tail, b.log = a.log ++ tail := by
  unfold step at h
  split at h
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨⟨op, k⟩, _, rfl⟩ := h
    cases op <;> first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩
  · simp only [bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
    obtain ⟨_, _, ⟨op, k⟩, _, rfl⟩ := h
    cases op <;> first | exact ⟨[], (List.append_nil _).symm⟩ | exact ⟨_, rfl⟩

theorem log {lsr a b n} (p : Path lsr a b n) : ∃ tail, b.log = a.log ++ tail := by
  induction p with
  | refl => exact ⟨[], (List.append_nil _).symm⟩
  | step h _ ih =>
    obtain ⟨xs, hx⟩ := step_log h
    obtain ⟨ys, hy⟩ := ih
    exact ⟨xs ++ ys, by rw [hy, hx, List.append_assoc]⟩

theorem segment {lsr s t u n k} (p : Path lsr s t n) (r : Path lsr s u k)
    (lk : k ≤ n) (uart : Uart t) :
    Uart u ∧ ∃ tail, writes t.log = writes u.log ++ tail := by
  obtain ⟨v, pre, post⟩ := ServicePlatformDoneCuts.split p k lk
  have := ServicePlatformDoneCuts.unique pre r
  subst v
  obtain ⟨xs, hx⟩ := log post
  constructor
  · intro e he
    apply uart
    rw [hx]
    exact List.mem_append_left _ he
  · exact ⟨writes xs, by rw [hx]; exact List.filterMap_append⟩

theorem earlier {lsr s t u n k} (p : Path lsr s t n) (r : Path lsr s u k)
    (lk : k ≤ n) (uart : Uart t) :
    Uart u ∧ (writes u.log).length ≤ (writes t.log).length := by
  obtain ⟨hu, xs, hx⟩ := segment p r lk uart
  exact ⟨hu, by rw [hx, List.length_append]; exact Nat.le_add_right _ _⟩

#print axioms log
#print axioms segment
#print axioms earlier
end FormLang.Architecture.ServicePlatformDoneMonotone
