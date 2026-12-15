import FormLang.Architecture.ServiceResidentRaw

/-! Ticket consumption in the resident projection, independent of ACK delivery. -/
namespace FormLang.Architecture.ServiceResident.Charge
open Backend.X64 Sys.KResident ServiceResidentWitnessElf

private theorem advance {s f r t q} (step : Sys.KServiceSession.Step s f r t)
    (eq : f.decode = some q) (ok : r ≠ .rejected) : q.epoch < (t q.owner).epoch := by
  have h := step.valid eq
  simp only [Sys.KService.applyOne, Prod.mk.injEq] at h
  simp only [h.2, ↓reduceIte]
  rw [h.1] at ok
  unfold Sys.KService.dispatch at ok ⊢
  split <;> rename_i deny
  · simp [deny] at ok
  · have current : q.epoch = (s q.owner).epoch := by omega
    split
    · exact Nat.lt_succ_of_le (Nat.le_of_eq current)
    · rename_i notCancel
      split
      · rename_i bad
        simp only [deny, notCancel, bad, ↓reduceIte] at ok
        exact (ok rfl).elim
      · exact Nat.lt_succ_of_le (Nat.le_of_eq current)

theorem spent {n s m t pre e post q} (tr : History n s (pre ++ e::post) m t)
    (eq : e.frame.decode = some q) (ok : e.response ≠ .rejected) :
    q.epoch < (t q.owner).epoch := by
  obtain ⟨_, _, suffix⟩ := tr.split
  cases suffix with
  | cons step tail =>
    rw [(tail.accounting q.owner).2]
    exact Nat.lt_of_lt_of_le (advance step eq ok) (Nat.le_add_right _ _)

theorem stale {n s m t pre e mid z post q r}
    (tr : History n s (pre ++ e::(mid ++ z::post)) m t)
    (eq : e.frame.decode = some q) (ok : e.response ≠ .rejected)
    (again : z.frame.decode = some r) (owner : r.owner = q.owner) (old : r.epoch ≤ q.epoch) :
    z.response = .rejected := by
  rw [← List.cons_append, ← List.append_assoc] at tr
  obtain ⟨u, before, after⟩ := tr.split
  have late : r.epoch < (u r.owner).epoch := by
    rw [owner]
    exact Nat.lt_of_le_of_lt old (spent before eq ok)
  cases after with
  | cons step _ =>
    exact (congrArg Prod.fst (step.valid again)).trans
      (congrArg Prod.fst (Sys.KService.stale Sys.KInvoke.engine _ _ late))

#print axioms spent
#print axioms stale
end FormLang.Architecture.ServiceResident.Charge
