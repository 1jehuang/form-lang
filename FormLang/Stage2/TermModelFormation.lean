import FormLang.Stage2.TermModelRegular

/-!
# Recovering sorted product premises from kernel typing

`Typing.regular` covers all eight rules. The key step for applications is
to invert formation of the function's type. For this we must first prove
preservation of the annotated derivation under *witness* reduction. The
beta case uses product compatibility of the actual conversion relation,
not injectivity of any semantic constructor. No normalization is needed.
-/
namespace FormLang.Stage2.TermKernel

variable {Γ : List Term} {t r f x a b c : Term}

namespace Model.Regular

theorem pi_inv (h : Regular Γ (.pi a b) c) :
    ∃ i j, Regular Γ a (.sort i) ∧ Regular (a :: Γ) b (.sort j) ∧
      Conv (.sort (piLevel i j)) c := by
  generalize eq : Term.pi a b = s at h
  induction h with
  | pi dom cod _ _ => cases eq; exact ⟨_, _, dom, cod, .refl⟩
  | convert _ _ conv ih _ =>
    obtain ⟨_, _, dom, cod, k⟩ := ih eq
    exact ⟨_, _, dom, cod, k.trans conv⟩
  | sort | var | lam | app => contradiction

private theorem lam_inv (h : Regular Γ (.lam a t) c) :
    ∃ b i j, Regular Γ a (.sort i) ∧ Regular (a :: Γ) b (.sort j) ∧
      Regular (a :: Γ) t b ∧ Conv (.pi a b) c := by
  generalize eq : Term.lam a t = s at h
  induction h with
  | lam dom cod body _ _ _ => cases eq; exact ⟨_, _, _, dom, cod, body, .refl⟩
  | convert _ _ conv ih _ =>
    obtain ⟨_, _, _, dom, cod, body, k⟩ := ih eq
    exact ⟨_, _, _, dom, cod, body, k.trans conv⟩
  | sort | var | pi | app => contradiction

private theorem app_inv (h : Regular Γ (.app f x) c) :
    ∃ a b i j, Regular Γ a (.sort i) ∧ Regular (a :: Γ) b (.sort j) ∧
      Regular Γ f (.pi a b) ∧ Regular Γ x a ∧ Conv (b.subst x 0) c := by
  generalize eq : Term.app f x = s at h
  induction h with
  | app dom cod fn arg _ _ _ _ => cases eq; exact ⟨_, _, _, _, dom, cod, fn, arg, .refl⟩
  | convert _ _ conv ih _ =>
    obtain ⟨_, _, _, _, dom, cod, fn, arg, k⟩ := ih eq
    exact ⟨_, _, _, _, dom, cod, fn, arg, k.trans conv⟩
  | sort | var | pi | lam => contradiction

private theorem retarget (h : Regular Γ t c) (ok : Context Γ)
    (new : Regular Γ r a) (eq : Conv a c) : Regular Γ r c := by
  obtain ⟨_, formed⟩ := h.formation ok
  exact .convert new formed eq

/-- In particular a reduct of a well-formed type remains well-formed at
its original sort, even when the reduction changes a binder's domain. -/
theorem reduce (h : Regular Γ t c) (ok : Context Γ) (red : Red t r) : Regular Γ r c := by
  induction red generalizing Γ c with
  | refl => exact h
  | trans _ _ ih ik => exact ik (ih h ok) ok
  | beta =>
    obtain ⟨_, _, _, _, _, _, fn, arg, eq⟩ := h.app_inv
    obtain ⟨_, _, _, domain, _, body, k⟩ := fn.lam_inv
    obtain ⟨dom, cod⟩ := k.pi_inj
    exact h.retarget ok (body.subst (.convert arg domain dom.symm))
      ((cod.subst .refl 0).trans eq)
  | pi dom _ ih ik =>
    obtain ⟨_, _, ha, hb, eq⟩ := h.pi_inv
    have cod := (ik hb (ok.cons ha)).changeDomain ha (.red dom)
    exact h.retarget ok (.pi (ih ha ok) cod) eq
  | lam dom _ ih ik =>
    obtain ⟨_, _, _, ha, hb, ht, eq⟩ := h.lam_inv
    have cod := hb.changeDomain ha (.red dom)
    have body := (ik ht (ok.cons ha)).changeDomain ha (.red dom)
    exact h.retarget ok (.lam (ih ha ok) cod body) (.trans (.symm (.red (.pi dom .refl))) eq)
  | app _ arg ih ik =>
    obtain ⟨_, _, _, _, ha, hb, hf, hx, eq⟩ := h.app_inv
    exact h.retarget ok (.app ha hb (ih hf ok) (ik hx ok))
      (.trans (.symm (.red (Red.subst .refl arg 0))) eq)

end Model.Regular

/-- Recover the implicit formation premises. The local context condition
is automatic for closed judgments and preserved by each typed binder. -/
theorem Typing.regular (h : Typing Γ t a) (ctx : Model.Regular.Context Γ) :
    Model.Regular Γ t a := by
  induction h with
  | sort => exact .sort
  | var hit => exact .var (.lookup hit)
  | closed _ ih => exact (ih Model.Regular.Context.empty).closed
  | pi _ _ ha hb => exact .pi (ha ctx) (hb (ctx.cons (ha ctx)))
  | lam _ _ ha ht =>
    have dom := ha ctx
    have body := ht (ctx.cons dom)
    obtain ⟨_, cod⟩ := body.formation (ctx.cons dom)
    exact .lam dom cod body
  | app _ _ red _ hf hx =>
    have fn := hf ctx
    have arg := hx ctx
    obtain ⟨_, product⟩ := fn.formation ctx
    obtain ⟨_, _, dom, cod, _⟩ := product.pi_inv
    exact .convert (.app dom cod fn arg) ((cod.subst arg).reduce ctx red) (.red red)
  | reduce _ red ih => exact (ih ctx).reduce ctx red
  | convert _ _ eq ht hb => exact .convert (ht ctx) (hb ctx) eq

end FormLang.Stage2.TermKernel
