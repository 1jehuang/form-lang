import FormLang.Stage2.TermRules

/-!
The `rewrite` and `intern` computations of `bootstrap/term.form` on decoded
trees. Rebuild an application by contracting a lambda head *even if it was
created by substitution*. The budget bounds recursion depth, not guest time,
allocation, or the number of cache hits. Exhaustion is a failed comparison,
never equality. No termination of unbounded reduction is assumed.
-/
namespace FormLang.Stage2.TermKernel.Term

/-- Meaning of word 5 of an interned record, including saturated subtraction. -/
def free : Term → Nat
  | .sort _ => 0
  | .var i => i
  | .pi a b | .lam a b => max a.free (b.free - 1)
  | .app f x => max f.free x.free

variable {t x f r : Term} {cut fuel : Nat}

theorem Scoped.free_le (ok : t.Scoped cut) : t.free ≤ cut := by
  induction t generalizing cut with
  | sort => exact Nat.zero_le _
  | var => exact ok.2
  | pi _ _ ha hb | lam _ _ ha hb =>
    exact Nat.max_le.mpr ⟨ha ok.1, Nat.sub_le_iff_le_add.mpr (hb ok.2)⟩
  | app _ _ hf hx => exact Nat.max_le.mpr ⟨hf ok.1, hx ok.2⟩

/-- Why `if [node + 5] <= cut goto result` works for both operations. -/
theorem skip (le : t.free ≤ cut) (n : Nat) (x : Term) :
    t.shift n cut = t ∧ t.subst x cut = t := by
  induction t generalizing cut with
  | sort => exact ⟨rfl, rfl⟩
  | var i =>
    change i ≤ cut at le
    simp [shift, subst, le]
  | pi _ _ ha hb | lam _ _ ha hb =>
    obtain ⟨left,right⟩ := Nat.max_le.mp le
    obtain ⟨sa,ra⟩ := ha left
    obtain ⟨sb,rb⟩ := hb (Nat.sub_le_iff_le_add.mp right)
    simp [shift, subst, sa, sb, ra, rb]
  | app _ _ hf hx =>
    obtain ⟨left,right⟩ := Nat.max_le.mp le
    obtain ⟨sf,rf⟩ := hf left
    obtain ⟨sx,rx⟩ := hx right
    simp [shift, subst, sf, sx, rf, rx]

@[simp] theorem shift_zero (t : Term) (cut : Nat) : t.shift 0 cut = t := by
  induction t generalizing cut <;> simp_all [shift]

theorem Normal.shift (ok : t.Normal) (n cut : Nat) : (t.shift n cut).Normal := by
  induction t generalizing cut with
  | sort | var => trivial
  | pi _ _ ha hb | lam _ _ ha hb => exact ⟨ha ok.1 cut, hb ok.2 (cut + 1)⟩
  | app f _ hf hx =>
    refine ⟨hf ok.1 cut, hx ok.2.1 cut, ?_⟩
    have notLam := ok.2.2
    cases f <;> exact notLam

/-- `intern`, tag 4. Only this constructor can expose a redex. -/
private def contract (sub : Term → Term → Option Term) (f x : Term) : Option Term :=
  match f with
  | .lam _ body => sub x body
  | _ => some (.app f x)

/-- Hereditary substitution on normal inputs, using one-based indices.
At a variable, the raw operation already gives a normal result. Composite
nodes must rebuild both children before deciding whether to contract. -/
def rewrite : Nat → Term → Nat → Term → Option Term
  | 0, _, _, _ => none
  | fuel + 1, x, cut, t =>
    if t.free ≤ cut then some t else
    match t with
    | .sort _ | .var _ => some (t.subst x cut)
    | .pi a b => do
      return .pi (← rewrite fuel x cut a) (← rewrite fuel x (cut+1) b)
    | .lam a b => do
      return .lam (← rewrite fuel x cut a) (← rewrite fuel x (cut+1) b)
    | .app f y => do
      let g ← rewrite fuel x cut f
      let z ← rewrite fuel x cut y
      contract (fun v body => rewrite fuel v 0 body) g z

/-- The application built by action 6 also goes through `intern`. -/
def applyNF (fuel : Nat) (f x : Term) : Option Term :=
  contract (fun v body => rewrite fuel v 0 body) f x

private theorem contract_sound {sub : Term → Term → Option Term}
    (substep : ∀ {v b y}, b.Normal → v.Normal → sub v b = some y →
      Red (b.subst v 0) y ∧ y.Normal)
    (fn : f.Normal) (arg : x.Normal) (ok : contract sub f x = some r) :
    Red (.app f x) r ∧ r.Normal := by
  cases f with
  | lam a b =>
    obtain ⟨red,norm⟩ := substep fn.2 arg ok
    exact ⟨.trans .beta red, norm⟩
  | sort | var | pi | app =>
    cases ok
    exact ⟨.refl, fn, arg, trivial⟩

/-- Every successful traversal implements raw substitution followed by
ordinary directed beta steps, with a normal output. No conversion premise. -/
theorem rewrite_sound (body : t.Normal) (arg : x.Normal)
    (ok : rewrite fuel x cut t = some r) : Red (t.subst x cut) r ∧ r.Normal := by
  induction fuel generalizing x cut t r with
  | zero => contradiction
  | succ fuel ih =>
    rw [rewrite.eq_def] at ok
    dsimp only at ok
    split at ok
    · rename_i le
      cases ok
      rw [(skip le 0 x).2]
      exact ⟨.refl, body⟩
    cases t with
    | sort => cases ok; exact ⟨.refl, trivial⟩
    | var i =>
      cases ok
      refine ⟨.refl, ?_⟩
      rw [subst]
      split
      · trivial
      split
      · exact arg.shift cut 0
      · trivial
    | pi a b | lam a b =>
      obtain ⟨u, left, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨v, right, eq⟩ := Option.bind_eq_some_iff.mp rest
      cases eq
      obtain ⟨ra, na⟩ := ih body.1 arg left
      obtain ⟨rb, nb⟩ := ih body.2 arg right
      first | exact ⟨.pi ra rb, na, nb⟩ | exact ⟨.lam ra rb, na, nb⟩
    | app f y =>
      obtain ⟨g, left, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨z, right, result⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨rf, nf⟩ := ih body.1 arg left
      obtain ⟨ry, ny⟩ := ih body.2.1 arg right
      obtain ⟨step, norm⟩ := contract_sound (fun hb hv => ih hb hv) nf ny result
      exact ⟨.trans (.app rf ry) step, norm⟩

theorem applyNF_sound (fn : f.Normal) (arg : x.Normal)
    (ok : applyNF fuel f x = some r) : Red (.app f x) r ∧ r.Normal :=
  contract_sound (fun hb hv => rewrite_sound hb hv) fn arg ok

/-- Exact comparison of represented terms. No implication from different
pointers and no test for extensional equality, eta or proof irrelevance. -/
def same (a b : Term) : Bool := decide (a = b)

@[simp] theorem same_iff {a b : Term} : same a b = true ↔ a = b := by simp [same]

theorem same_sound {a b : Term} (ok : same a b = true) : Conv a b := by
  cases same_iff.mp ok
  exact .red .refl

/-- A successful comparison after rewriting in particular certifies a
conversion of the *raw* substituted type, not just the final bank of nodes. -/
theorem rewrite_conversion {a : Term} (body : t.Normal) (arg : x.Normal)
    (ok : rewrite fuel x cut t = some r) (hit : same r a = true) :
    Conv (t.subst x cut) a :=
  .trans (.red (rewrite_sound body arg ok).1) (same_sound hit)

end FormLang.Stage2.TermKernel.Term
