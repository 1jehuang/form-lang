import FormLang.Levenshtein.Schedule
open FormLang FormLang.BoundLedger FormLang.Levenshtein.Schedule

-- Same label, different obligations. Never dispatch a proof by string.
private def rules : List (Rule iface) :=
  [⟨"policy", fun q => q = body⟩, ⟨"policy", fun _ => True⟩]

private theorem valid (rs : List (Rule iface)) : Bound spec rs exactCost :=
  fun q ok _ => lower_bound q ok

private def unknown : Reviewer (I := iface) spec exactCost := fun _ _ _ => .unresolved
private def dropAll : Reviewer (I := iface) spec exactCost :=
  fun _ rest _ => .unnecessary (valid rest)

example : (valid rules).audit = [("policy", .unresolved), ("policy", .unresolved)] := rfl
example : (valid rules).audit dropAll = schedule.toFnEvidence.audit rules := rfl
example : unknown.reduce (valid rules) = none := rfl
example : (dropAll.reduce (valid rules)).map (·.rules.length) = some 0 := rfl

private def contract : Claim :=
  ⟨[⟨"clock", True⟩, ⟨"clock", False⟩], False, fun h => h ⟨"clock", False⟩ (by simp)⟩

private def checkClock (i : Fin contract.ledger.length) : contract.Review i := by
  match i with
  | ⟨0,_⟩ => exact .environmental "test model v1" (by decide) trivial
  | ⟨1,_⟩ => exact .necessary (by
      change Ledger.Holds [⟨"clock", True⟩]
      intro a h
      rw [List.mem_singleton.mp h]; trivial) (fun h => h)
  | ⟨_+2,h⟩ => exact False.elim (by change _ < 2 at h; omega)

example : contract.audit checkClock =
    [("clock", .environmental "test model v1"), ("clock", .necessary)] := rfl
example : contract.audit = [("clock", .unresolved), ("clock", .unresolved)] := rfl

#guard (valid rules).audit dropAll == [("policy", .unnecessary), ("policy", .unnecessary)]
#guard schedule.toFnEvidence.audit rules == (valid rules).audit dropAll
#print axioms FormLang.BoundLedger.Bound.audit_names
#print axioms FormLang.BoundLedger.Reduced.irredundant
#print axioms FormLang.Claim.audit_count
