import FormLang.Stage2.TermKernel
import FormLang.Stage2.TermModelTyping

/-!
# Relative mathematical soundness of checked term declarations

`check_semantic` starts with the executable Boolean check. For every row
in its actual verified table, the expanded witness denotes an inhabitant of
the target, and theorem rows denote true propositions. `verifyWith_forall`
specializes a checked universal theorem to **any** semantic argument, not
just one that can itself be encoded or checked.

These are implications for every external `Model D`. No model, in particular
no nontrivial model or empty proposition, is asserted to exist here. This is
not a correctness theorem about parsing, guest execution or resource bounds.
The independent normal-form exclusion in `TermConsistency` needs no model.
-/
namespace FormLang.Stage2.TermKernel

universe u
variable {D : Type u} {M : Model D} {Γ : List Term} {ρ : Nat → D}
  {t p a b : Term} {m : Mode} {words : List Nat} {declared : Nat}
  {ds : List Decl} {d : Decl}

/-- A proof of a proposition convertible to a universal statement yields
truth of each instance. The realizer is the *same* proof applied to the
chosen argument. Its type is a proposition by inversion of the product level. -/
theorem Typing.forall_true (proof : Typing Γ t p) (formed : Typing Γ p (.sort 0))
    (env : M.Typed Γ ρ) (view : Conv p (.pi a b)) (x : D) (arg : M.mem x (M.eval ρ a)) :
    M.Holds (M.eval (Model.push x ρ) b) := by
  obtain ⟨i, j, level, _, family⟩ := formed.pi_sorts env view
  have zero : j = 0 := by unfold piLevel at level; split at level <;> omega
  subst j
  exact ⟨family x arg, M.app (M.eval ρ t) x,
    (formed.mem_pi_iff env view _).mp (proof.sound env) x arg⟩

/-- What the interpretation says about a decoded row. All environments
are allowed since the checker yields closed targets and witnesses. -/
structure Model.Satisfies (M : Model D) (d : Decl) : Prop where
  formation : ∀ ρ, M.mem (M.eval ρ d.target) (M.univ d.level)
  witness : ∀ ρ, M.mem (M.eval ρ d.witness) (M.eval ρ d.target)
  truth : d.kind = .thm → ∀ ρ, M.Holds (M.eval ρ d.target)

variable (M)

theorem Certified.semantic (row : Certified d) : M.Satisfies d := by
  refine ⟨fun _ => row.formation.sound .empty, fun _ => row.proof.sound .empty, ?_⟩
  intro kind ρ
  obtain ⟨formed, proof⟩ := row.theorem_typing kind
  exact ⟨formed.sound .empty, M.eval ρ d.witness, proof.sound .empty⟩

/-- Both verifier profiles, including definitions as well as theorems. -/
theorem verifyWith_semantic (ok : verifyWith m words = .ok ds) (mem : d ∈ ds) :
    M.Satisfies d := ((verifyWith_sound ok).2.1.mem mem).semantic M

/-- The Boolean test alone supplies the whole interpreted table and its
length. The target is checked at the declared level, not just some sort. -/
theorem check_semantic (ok : check words declared = true) :
    ∃ ds, verify words = .ok ds ∧ ds.length = declared ∧ 0 < declared ∧
      ∀ d ∈ ds, M.Satisfies d := by
  obtain ⟨ds, verified, size, pos, checked⟩ := check_sound ok
  exact ⟨ds, verified, size, pos, fun _ mem => (checked.mem mem).semantic M⟩

/-- The actual theorem row supplies both the proposition sort and the
witness. No typing premise about the domain, family or argument term is
needed. For a literal product target `view` can be `Conv.refl`. -/
theorem verifyWith_forall (ok : verifyWith m words = .ok ds) (mem : d ∈ ds)
    (kind : d.kind = .thm) (view : Conv d.target (.pi a b)) (ρ : Nat → D)
    (x : D) (arg : M.mem x (M.eval ρ a)) : M.Holds (M.eval (Model.push x ρ) b) := by
  obtain ⟨formed, proof⟩ := ((verifyWith_sound ok).2.1.mem mem).theorem_typing kind
  exact proof.forall_true formed .empty view x arg

/-- From Boolean acceptance to truth of every instance of every committed
universal theorem in the very table returned by `verify`. -/
theorem check_forall (ok : check words declared = true) :
    ∃ ds, verify words = .ok ds ∧ ds.length = declared ∧
      ∀ d ∈ ds, d.kind = .thm → ∀ {a b}, Conv d.target (.pi a b) →
        ∀ ρ x, M.mem x (M.eval ρ a) → M.Holds (M.eval (Model.push x ρ) b) := by
  obtain ⟨ds, verified, size, _⟩ := check_sound ok
  exact ⟨ds, verified, size, fun _ mem kind _ _ view => verifyWith_forall M verified mem kind view⟩

end FormLang.Stage2.TermKernel
