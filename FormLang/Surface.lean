import FormLang.BoundLedger

/-!
# The surface contract: `fn ... ensures ... cost ...`, effects, budgets, packages

A function declaration in the language elaborates to a `Fn`: its program, the
functional spec it spec, its exact cost function, its lower bound, and the
proofs. Signatures expose effects derived from the cost function, so nothing
expensive is implicit. Budgets are fields the checker demands.

Packages ship theorems: a package exports a model interface and an exact
implementation of it. Callers are proven against the model only, so a new
version with the same model leaves every caller's behaviour and cost unchanged
(`version_compatible`): only the package's own proof is redone.
-/

namespace FormLang
variable {R : Type}

structure FnEvidence (I : Iface R) where
  body : Prog I.Op I.St
  spec : I.St → I.St → Prop
  costFn : I.St → Cost R
  lowerBound : I.St → Cost R
  spec_ok : ∀ s, spec s (post I body s)
  cost_exact : ∀ s, cost I body s = costFn s
  lb_valid : LowerBound I spec lowerBound

namespace FnEvidence
variable {I : Iface R}

/-- `lb_valid` already quantifies over every correct program on I. Consequently
any additional competitor restrictions proposed here are redundant. This does
not discharge assumptions built into I, the spec, or a lower-layer bridge. -/
def audit (f : FnEvidence I) (rules : List (BoundLedger.Rule I)) :=
  let valid (rs : List (BoundLedger.Rule I)) : BoundLedger.Bound f.spec rs f.lowerBound :=
    fun q ok _ => f.lb_valid q ok
  (valid rules).audit (fun _ rest _ => .unnecessary (valid rest))

/-- The reported gap is always valid against every correct program. -/
theorem gap_known (f : FnEvidence I) (gap : I.St → Cost R) (hg : WithinGap I f.body f.lowerBound gap) :
    ∀ Q, Meets I f.spec Q → ∀ s, f.costFn s ≤ cost I Q s + gap s := by
  intro Q hQ s; rw [← f.cost_exact]; exact gap_vs_any f.lb_valid hg Q hQ s

/-- Resource `r` is labelled optimal when the exact cost meets the lower bound. -/
def OptimalOn (f : FnEvidence I) (r : R) : Prop := ∀ s, (f.costFn s).get r = (f.lowerBound s).get r

/-- Optimal on every resource means optimal outright. -/
theorem optimal_of_all (f : FnEvidence I) (h : ∀ r, f.OptimalOn r) : Optimal I f.spec f.body :=
  ⟨f.spec_ok, fun Q hQ s r => by rw [f.cost_exact, h r s]; exact f.lb_valid Q hQ s r⟩

/-- Effects in the signature: resource `r` may be used iff some state uses it. -/
def Uses (f : FnEvidence I) (r : R) : Prop := ∃ s, 0 < (f.costFn s).get r

/-- A signature that declares resource `r` unused is a proof that `r` is never used. -/
theorem not_uses (f : FnEvidence I) (r : R) (h : ¬ f.Uses r) : ∀ s, (cost I f.body s).get r = 0 := by
  intro s; rw [f.cost_exact]
  exact Nat.eq_zero_of_not_pos fun hp => h ⟨s, hp⟩

/-- A budget enforced at check time. -/
structure Budgeted (f : FnEvidence I) (budget : I.St → Cost R) : Prop where
  within : ∀ s, f.costFn s ≤ budget s

theorem Budgeted.holds {f : FnEvidence I} {b : I.St → Cost R} (h : Budgeted f b) (s : I.St) :
    cost I f.body s ≤ b s := by rw [f.cost_exact]; exact h.within s

end FnEvidence

/-- A public declaration names the strength of its guarantee at its type. -/
inductive OptimalityGrade where | full | pareto

/-- Raw behavior, exact cost and a lower bound are evidence, not a released function.
Full declarations attain their advertised bound on every resource; Pareto declarations
rule out any correct competitor that improves one resource without worsening another. -/
structure Fn (I : Iface R) (grade : OptimalityGrade) extends FnEvidence I where
  certificate : match grade with
    | .full => ∀ r, toFnEvidence.OptimalOn r
    | .pareto => Pareto I spec body

theorem Fn.optimal {I : Iface R} (f : Fn I .full) : Optimal I f.spec f.body :=
  f.toFnEvidence.optimal_of_all f.certificate

theorem Fn.pareto {I : Iface R} {g : OptimalityGrade} (f : Fn I g) : Pareto I f.spec f.body := by
  cases g with
  | full => exact Pareto.of_optimal f.optimal
  | pareto => exact f.certificate

/-- A package: a model interface plus a version implementing it on `L`. -/
structure Pkg (I L : Iface R) where
  impl : Impl I L
  ledger : Ledger

/-- **Versions are checked by proof.** Two versions with the same model give every
caller program the same behaviour and cost, whatever their internals. -/
theorem version_compatible {I L : Iface R} (v1 v2 : Pkg I L) (habs : v1.impl.abs = v2.impl.abs)
    (P : Prog I.Op I.St) (t : L.St) :
    v1.impl.abs (post L (v1.impl.compile P) t) = v2.impl.abs (post L (v2.impl.compile P) t) ∧
    cost L (v1.impl.compile P) t = cost L (v2.impl.compile P) t := by
  rw [v1.impl.post_compile, v2.impl.post_compile, v1.impl.cost_compile, v2.impl.cost_compile, habs]
  exact ⟨rfl, rfl⟩

end FormLang
