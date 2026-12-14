import FormLang.Sys.KServiceSession

/-!
# Prefixes and replay in retained wire sessions

Receipt positions count all frames. The ledger between two positions counts
only decoded requests, since malformed frames leave the bank unchanged.
-/
namespace FormLang.Sys.KServiceSession
open KService

/-- Cut a session at any frame boundary, including before or after a malformed frame. -/
theorem Run.split_append {s xs ys rs u} (h : Run s (xs ++ ys) rs u) :
    ∃ t, Run s xs (rs.take xs.length) t ∧ Run t ys (rs.drop xs.length) u := by
  induction xs generalizing s rs with
  | nil => exact ⟨s, .nil s, h⟩
  | cons f xs ih =>
    cases h with
    | cons step rest =>
      obtain ⟨t, left, right⟩ := ih rest
      exact ⟨t, .cons step left, right⟩

/-- Even a changed payload cannot spend an already stale ticket after a wire history. -/
theorem Run.stale_after {s fs rs t f q r u} (h : Run s fs rs t)
    (next : Step t f r u) (ok : f.decode = some q) (old : q.epoch < (s q.owner).epoch) :
    r = .rejected ∧ u = t := by
  have eq := next.valid ok
  rw [h.final_bank, KServiceLedger.stale_after _ _ _ old] at eq
  exact ⟨congrArg Prod.fst eq, (congrArg Prod.snd eq).trans h.final_bank.symm⟩

/-- A non-rejected frame cannot be spent twice, regardless of intervening traffic. -/
theorem Run.no_replay {s f r t fs rs u r' v} (h : Run t fs rs u)
    (first : Step s f r t) (accepted : r ≠ .rejected) (again : Step u f r' v) :
    r' = .rejected ∧ v = u := by
  cases ok : f.decode with
  | none => exact (accepted (first.malformed_unchanged ok).1).elim
  | some q =>
    have spent : (applyOne KInvoke.engine s q).1 ≠ .rejected := by
      rw [← first.valid ok]
      exact accepted
    have bank := (Run.cons first h).final_bank
    rw [List.filterMap_cons, ok] at bank
    have eq := again.valid ok
    rw [bank, KServiceLedger.no_replay _ _ _ spent] at eq
    exact ⟨congrArg Prod.fst eq, (congrArg Prod.snd eq).trans bank.symm⟩

end FormLang.Sys.KServiceSession
