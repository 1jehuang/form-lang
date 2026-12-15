import FormLang.Ledger

namespace FormLang.Statistics

/-- Identifiers supplied by the reporter, not authenticated by the kernel. -/
structure Provenance where
  dataset : String
  environment : String
  sampling : String
  artifact : String
  units : String

inductive Category where
  | proved
  | conditional
  | observed (source : Provenance)
  | inferred (source : Provenance)
  | distributional

/-- Both children must use the same scope. Empirical leaves name the report
whose truth must be assumed, rather than supplying a proof of its content. -/
inductive Evidence (scope : Prop) where
  | proved (concl : Prop) (proof : scope → concl)
  | conditional (ledger : Ledger) (concl : Prop) (proof : ledger.Holds → scope → concl)
  | observed (source : Provenance) (report : Assumption)
  | inferred (source : Provenance) (report : Assumption) (model : Ledger)
  | distributional (ledger : Ledger) (concl : Prop) (proof : ledger.Holds → scope → concl)
  | combine (left right : Evidence scope)

namespace Evidence
variable {scope : Prop}

def categories : Evidence scope → List Category
  | .proved .. => [.proved]
  | .conditional .. => [.conditional]
  | .observed src _ => [.observed src]
  | .inferred src .. => [.inferred src]
  | .distributional .. => [.distributional]
  | .combine a b => a.categories ++ b.categories

def ledger : Evidence scope → Ledger
  | .proved .. => []
  | .conditional l .. | .distributional l .. => l
  | .observed _ r => [r]
  | .inferred _ r model => r :: model
  | .combine a b => a.ledger ++ b.ledger

def conclusion : Evidence scope → Prop
  | .proved p _ | .conditional _ p _ | .distributional _ p _ => p
  | .observed _ r | .inferred _ r _ => r.stmt
  | .combine a b => a.conclusion ∧ b.conclusion

theorem sound (e : Evidence scope) : e.ledger.Holds → scope → e.conclusion := by
  induction e with
  | proved _ h => exact fun _ => h
  | conditional _ _ h | distributional _ _ h => exact h
  | observed _ r | inferred _ r _ => exact fun h _ => h r (List.Mem.head _)
  | combine a b ha hb =>
    intro h s
    obtain ⟨hl, hr⟩ := Ledger.holds_append.mp (show (a.ledger ++ b.ledger).Holds from h)
    exact ⟨ha hl s, hb hr s⟩

/-- Logical projection only. Retain the evidence tree for source attribution. -/
def toClaim (e : Evidence scope) : Claim :=
  ⟨e.ledger, scope → e.conclusion, e.sound⟩

theorem combine_holds (a b : Evidence scope) :
    (a.combine b).toClaim.ledger.Holds ↔ a.ledger.Holds ∧ b.ledger.Holds :=
  Ledger.holds_append

theorem combine_disclosure (a b : Evidence scope) :
    (a.combine b).toClaim.ledger = a.ledger ++ b.ledger ∧
    (a.combine b).categories = a.categories ++ b.categories ∧
    (a.combine b).toClaim.concl = (scope → a.conclusion ∧ b.conclusion) :=
  ⟨rfl, rfl, rfl⟩

/-- Even deeply nested reports prevent use of Claim.unconditional. -/
theorem empirical_not_unconditional (e : Evidence scope) (src : Provenance)
    (h : .observed src ∈ e.categories ∨ .inferred src ∈ e.categories) :
    e.toClaim.ledger ≠ [] := by
  change e.ledger ≠ []
  induction e with
  | combine a b ha hb =>
    simp only [categories, List.mem_append] at h
    intro he
    obtain ⟨hl, hr⟩ := List.append_eq_nil_iff.mp (show a.ledger ++ b.ledger = [] from he)
    rcases h with ((l | r) | (l | r))
    · exact ha (.inl l) hl
    · exact hb (.inl r) hr
    · exact ha (.inr l) hl
    · exact hb (.inr r) hr
  | _ => simp [categories, ledger] at h ⊢

end Evidence

/-- Register a scoped theorem without assuming that its scope actually holds. -/
def distributionalClaim (scope : Prop) (ledger : Ledger) (concl : Prop)
    (proof : ledger.Holds → scope → concl) : Claim :=
  (Evidence.distributional (scope := scope) ledger concl proof).toClaim

end FormLang.Statistics
