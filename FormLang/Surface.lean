import FormLang.Gap
import FormLang.Ledger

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

structure Fn (I : Iface R) where
  body : Prog I.Op I.St
  spec : I.St → I.St → Prop
  costFn : I.St → Cost R
  lowerBound : I.St → Cost R
  spec_ok : ∀ s, spec s (post I body s)
  cost_exact : ∀ s, cost I body s = costFn s
  lb_valid : LowerBound I spec lowerBound

namespace Fn
variable {I : Iface R}

/-- The reported gap is always valid against every correct program. -/
theorem gap_known (f : Fn I) (gap : I.St → Cost R) (hg : WithinGap I f.body f.lowerBound gap) :
    ∀ Q, Meets I f.spec Q → ∀ s, f.costFn s ≤ cost I Q s + gap s := by
  intro Q hQ s; rw [← f.cost_exact]; exact gap_vs_any f.lb_valid hg Q hQ s

/-- Resource `r` is labelled optimal when the exact cost meets the lower bound. -/
def OptimalOn (f : Fn I) (r : R) : Prop := ∀ s, (f.costFn s).get r = (f.lowerBound s).get r

/-- Optimal on every resource means optimal outright. -/
theorem optimal_of_all (f : Fn I) (h : ∀ r, f.OptimalOn r) : Optimal I f.spec f.body :=
  ⟨f.spec_ok, fun Q hQ s r => by rw [f.cost_exact, h r s]; exact f.lb_valid Q hQ s r⟩

/-- Effects in the signature: resource `r` may be used iff some state uses it. -/
def Uses (f : Fn I) (r : R) : Prop := ∃ s, 0 < (f.costFn s).get r

/-- A signature that declares resource `r` unused is a proof that `r` is never used. -/
theorem not_uses (f : Fn I) (r : R) (h : ¬ f.Uses r) : ∀ s, (cost I f.body s).get r = 0 := by
  intro s; rw [f.cost_exact]
  exact Nat.eq_zero_of_not_pos fun hp => h ⟨s, hp⟩

/-- A budget enforced at check time. -/
structure Budgeted (f : Fn I) (budget : I.St → Cost R) : Prop where
  within : ∀ s, f.costFn s ≤ budget s

theorem Budgeted.holds {f : Fn I} {b : I.St → Cost R} (h : Budgeted f b) (s : I.St) :
    cost I f.body s ≤ b s := by rw [f.cost_exact]; exact h.within s

end Fn

/-- A release surface for functions that must attain their lower bound on
every modeled resource. A plain `Fn` is not implicitly promoted. -/
structure ZeroGapFn (I : Iface R) extends Fn I where
  zeroGap : ∀ r, toFn.OptimalOn r

theorem ZeroGapFn.optimal {I : Iface R} (f : ZeroGapFn I) :
    Optimal I f.spec f.body := f.toFn.optimal_of_all f.zeroGap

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
