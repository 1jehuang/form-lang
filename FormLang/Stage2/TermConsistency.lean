import FormLang.Stage2.TermKernel
import FormLang.Stage2.TermConsistencyTyping

/-!
# Consistency of checked kernel declarations at `∀ P : Prop, P`

The checked table contains **normal witnesses**, not merely types. We
prove directly from the rules that a closed normal inhabitant of this
product would have to be a lambda. Its body would inhabit the variable
`P` in a context containing only `P : Prop`, which is impossible by a
second normal-form inversion. The same argument works at every sort.

`check_consistent` needs only the executable acceptance test. It applies
to definitions as well as theorems. This is a syntactic exclusion result
for the decoded action checker, not a proof that arbitrary derivations
normalize, a model of all propositions, or a verification of guest execution.
-/
namespace FormLang.Stage2.TermKernel

variable {Γ : List Term} {t r a b : Term} {u : Nat}

/-- In a context where every variable has a sort as type up to conversion,
there is no neutral function head. A normal term either has a sort as type
or is a lambda with its corresponding product type. -/
theorem CoreTyping.normal_head (h : CoreTyping Γ t a) (normal : t.Normal)
    (ctx : ∀ {i c}, Binding Γ i c → ∃ u, Conv (.sort u) c) :
    (∃ u, Conv (.sort u) a) ∨
    (∃ c x d, t = .lam c x ∧ CoreTyping (c :: Γ) x d ∧ Conv (.pi c d) a) := by
  induction h with
  | sort eq | pi _ _ eq _ _ => exact .inl ⟨_, eq⟩
  | var p eq =>
    obtain ⟨_, k⟩ := ctx p
    exact .inl ⟨_, k.trans eq⟩
  | lam _ body eq _ _ => exact .inr ⟨_, _, _, rfl, body, eq⟩
  | app _ _ _ ih _ =>
    rcases ih normal.1 ctx with ⟨_, eq⟩ | ⟨_, _, _, rfl, _⟩
    · exact False.elim eq.sort_not_pi
    · exact False.elim normal.2.2

/-- Closed canonical forms at a product with normal domain. The explicit
domain on the witness is exactly the given one, not just convertible. -/
theorem CoreTyping.closed_pi (h : CoreTyping [] t (.pi a b)) (normal : t.Normal)
    (domain : a.Normal) : ∃ x, t = .lam a x ∧ CoreTyping [a] x b := by
  rcases h.normal_head normal (by intro i c p; cases p) with
    ⟨_, eq⟩ | ⟨c, x, d, rfl, body, eq⟩
  · exact False.elim eq.sort_not_pi
  · obtain ⟨dom, cod⟩ := eq.pi_inj
    cases dom.eq_of_normal normal.1 domain
    exact ⟨x, rfl, body.convert cod⟩

private theorem no_sort_variable (h : CoreTyping [.sort u] t (.var 1))
    (normal : t.Normal) : False := by
  have ctx : ∀ {i c}, Binding [.sort u] i c → ∃ v, Conv (.sort v) c := by
    intro i c p
    cases p with
    | here => exact ⟨u, .refl⟩
    | there q => cases q
  rcases h.normal_head normal ctx with ⟨_, eq⟩ | ⟨_, _, _, _, _, eq⟩
  · cases eq.eq_of_normal trivial trivial
  · exact eq.symm.var_not_pi

/-- A closed derivation with any normal reduct of its witness cannot have
an arbitrary-sort empty product as type, even up to a conversion zigzag. -/
theorem Typing.no_normal_all (h : Typing [] t a) (red : Red t r) (normal : r.Normal) :
    ¬ Conv a (.pi (.sort u) (.var 1)) := by
  intro eq
  obtain ⟨x, rfl, body⟩ := ((h.core.reduce red).convert eq).closed_pi normal trivial
  exact no_sort_variable body normal.2

/-- The excluded proposition itself is well-formed in the original rules. -/
theorem false_formation : Typing [] (.pi (.sort 0) (.var 1)) (.sort 0) :=
  .pi (u := 1) (v := 0) .sort (.var (i := 0) (a := .sort 0) rfl)

theorem Typing.no_normal_false (normal : t.Normal) :
    ¬ Typing [] t (.pi (.sort 0) (.var 1)) :=
  fun h => h.no_normal_all .refl normal .refl

/-- No semantic soundness or normalization hypothesis. The witness and
its normality both come from the certificate. -/
theorem Certified.not_conv_false {d : Decl} (h : Certified d) :
    ¬ Conv d.target (.pi (.sort 0) (.var 1)) :=
  h.proof.no_normal_all .refl h.witnessNormal

theorem Certified.not_false {d : Decl} (h : Certified d) :
    d.target ≠ .pi (.sort 0) (.var 1) := by
  intro eq
  exact h.not_conv_false (eq ▸ Conv.refl)

/-- Every committed row in every profile excludes even an indirectly
convertible target. No theorem-kind or formation side condition is needed. -/
theorem verifyWith_consistent {m : Mode} {words : List Nat} {ds : List Decl} {d : Decl}
    (ok : verifyWith m words = .ok ds) (mem : d ∈ ds) :
    ¬ Conv d.target (.pi (.sort 0) (.var 1)) :=
  ((verifyWith_sound ok).2.1.mem mem).not_conv_false

/-- The actual accepted table, with its declared length, cannot contain
a theorem or definition whose normalized target is `∀ P : Prop, P`. -/
theorem check_consistent {words : List Nat} {declared : Nat} (ok : check words declared = true) :
    ∃ ds, verify words = .ok ds ∧ ds.length = declared ∧
      ∀ d ∈ ds, d.target ≠ .pi (.sort 0) (.var 1) := by
  obtain ⟨ds, verified, size, _, checked⟩ := check_sound ok
  exact ⟨ds, verified, size, fun _ mem => (checked.mem mem).not_false⟩

end FormLang.Stage2.TermKernel
