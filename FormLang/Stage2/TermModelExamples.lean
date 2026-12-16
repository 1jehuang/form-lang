import FormLang.Stage2.TermModel
import FormLang.Stage2.TermKernelExamples

/-! Concrete checks of the relative theorems on the shipped decoded examples.
The algebra and the inputs to the verified proof remain arbitrary. -/
namespace FormLang.Stage2.TermKernel.Regression

universe u
variable {D : Type u} (M : Model D) (ρ : Nat → D)

/-- `KernelClient.form` proves `∀ P : Prop, P → P`. Apply the accepted
proof to an external proposition code. The resulting statement is entirely
algebraic: the product of `p` with the constant family `K p` is true. -/
theorem client_implication (p : D) (prop : M.mem p (M.univ 0)) :
    M.Holds (M.prod p (M.app M.K p)) := by
  obtain ⟨ds, verified, _, all⟩ := check_forall M client_count.1
  rw [client_table] at verified
  cases verified
  exact all idRow (by simp) rfl (a := .sort 0) (b := .pi (.var 1) (.var 2))
    .refl (fun _ => M.K) p prop

/-- The actual witness from that table realizes the universal statement
and computes to the identity, even on inputs not denoted by any term. -/
theorem client_realizer :
    M.mem (M.eval ρ idWitness) (M.eval ρ idTarget) ∧
      ∀ p x, M.app (M.app (M.eval ρ idWitness) p) x = x := by
  obtain ⟨ds, verified, _, _, rows⟩ := check_semantic M client_count.1
  rw [client_table] at verified
  cases verified
  refine ⟨(rows idRow (by simp)).witness ρ, ?_⟩
  intro p x
  rw [idWitness, Model.eval_lam, Model.app_abs, Model.eval_lam, Model.app_abs]
  rfl

/-- An expanded view can contain an arbitrary ill-scoped or untyped
argument. Product sorting comes from the formed common reduct, not `junk`. -/
theorem client_beta_view (junk : Term) (p : D)
    (prop : M.mem p (M.eval ρ (.app (.lam junk (.sort 0)) junk))) :
    M.mem (M.app (M.eval ρ idWitness) p) (M.prod p (M.app M.K p)) := by
  have view : Conv idTarget (.pi (.app (.lam junk (.sort 0)) junk) (.pi (.var 1) (.var 2))) :=
    .symm (.red (.pi .beta .refl))
  have meaning := client_checked.1.mem_pi_iff (M := M) (ρ := ρ) .empty view (M.eval ρ idWitness)
  exact meaning.mp (client_realizer M ρ).1 p prop

/-- The small profile's hereditary beta example is a definition at a
positive level, not a theorem. Its reduced witness inhabits `Prop → Prop`. -/
theorem small_prop_function :
    M.mem (M.abs ρ (.var 1)) (M.prod (M.univ 0) (M.app M.K (M.univ 0))) := by
  have row := verifyWith_semantic M nested_beta (List.mem_singleton_self _)
  exact row.witness ρ

end FormLang.Stage2.TermKernel.Regression
