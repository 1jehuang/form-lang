import Init

/-!
Declarative counterpart of `KernelTyping.form` for the five constructors in
`bootstrap/term.form`. Terms are already expanded: neither a global constant
nor an assumed theorem is a constructor. Local indices start at one.

This is a typing judgment, not a consistency proof. Closed weakening, forward
reduction of a witness and normalized substitution in the application rule
are rules of this presentation. In particular, symmetric conversion of a
*type* does not license beta expansion of a witness.
-/
namespace FormLang.Stage2.TermKernel

inductive Term where
  | sort (level : Nat)
  | var (index : Nat)
  | pi (domain body : Term)
  | lam (domain body : Term)
  | app (fn arg : Term)
  deriving DecidableEq, Repr

namespace Term

/-- Raise every index free at the cutoff. A binder binds only in its body. -/
def shift (t : Term) (n cut : Nat) : Term :=
  match t with
  | .sort u => .sort u
  | .var i => .var (if i ≤ cut then i else i + n)
  | .pi a b => .pi (a.shift n cut) (b.shift n (cut + 1))
  | .lam a b => .lam (a.shift n cut) (b.shift n (cut + 1))
  | .app f x => .app (f.shift n cut) (x.shift n cut)

/-- Raw capture-avoiding substitution. The deleted binder was at `cut + 1`.
Inserting `x` under the intervening binders raises its free indices. -/
def subst (t x : Term) (cut : Nat) : Term :=
  match t with
  | .sort u => .sort u
  | .var i =>
    if i ≤ cut then .var i else if i = cut + 1 then x.shift cut 0 else .var (i - 1)
  | .pi a b => .pi (a.subst x cut) (b.subst x (cut + 1))
  | .lam a b => .lam (a.subst x cut) (b.subst x (cut + 1))
  | .app f y => .app (f.subst x cut) (y.subst x cut)

def NotLam : Term → Prop
  | .lam .. => False
  | _ => True

def Normal : Term → Prop
  | .sort _ | .var _ => True
  | .pi a b | .lam a b => a.Normal ∧ b.Normal
  | .app f x => f.Normal ∧ x.Normal ∧ f.NotLam

/-- Rules out index zero as well as dangling free variables. -/
def Scoped (d : Nat) : Term → Prop
  | .sort _ => True
  | .var i => 0 < i ∧ i ≤ d
  | .pi a b | .lam a b => a.Scoped d ∧ b.Scoped (d + 1)
  | .app f x => f.Scoped d ∧ x.Scoped d

variable {t x : Term} {d e : Nat}

theorem Scoped.mono (ok : t.Scoped d) (le : d ≤ e) : t.Scoped e := by
  induction t generalizing d e with
  | sort => trivial
  | var => exact ⟨ok.1, Nat.le_trans ok.2 le⟩
  | pi _ _ ha hb | lam _ _ ha hb => exact ⟨ha ok.1 le, hb ok.2 (Nat.succ_le_succ le)⟩
  | app _ _ hf hx => exact ⟨hf ok.1 le, hx ok.2 le⟩

theorem Scoped.shift (ok : t.Scoped d) (n cut : Nat) :
    (t.shift n cut).Scoped (d + n) := by
  induction t generalizing d cut with
  | sort => trivial
  | var =>
    simp only [Term.shift, Scoped] at *
    split
    · exact ⟨ok.1, Nat.le_trans ok.2 (Nat.le_add_right _ _)⟩
    · exact ⟨Nat.lt_of_lt_of_le ok.1 (Nat.le_add_right _ _), Nat.add_le_add_right ok.2 n⟩
  | pi _ _ ha hb | lam _ _ ha hb =>
    exact ⟨ha ok.1 cut, by simpa [Nat.add_right_comm d 1 n] using hb ok.2 (cut + 1)⟩
  | app _ _ hf hx => exact ⟨hf ok.1 cut, hx ok.2 cut⟩

theorem Scoped.subst {cut : Nat} (ok : t.Scoped (d + cut + 1)) (arg : x.Scoped d) :
    (t.subst x cut).Scoped (d + cut) := by
  induction t generalizing cut with
  | sort => trivial
  | var =>
    rw [Term.subst]
    simp only [Scoped] at ok
    split
    · rename_i le
      exact ⟨ok.1, Nat.le_trans le (Nat.le_add_left _ _)⟩
    split
    · exact arg.shift cut 0
    · exact ⟨by omega, Nat.sub_le_iff_le_add.mpr ok.2⟩
  | pi _ _ ha hb | lam _ _ ha hb => exact ⟨ha ok.1, hb (cut := cut + 1) ok.2⟩
  | app _ _ hf hx => exact ⟨hf ok.1, hx ok.2⟩

end Term

/-- Directed compatible beta reduction. No reference to a checker or fuel. -/
inductive Red : Term → Term → Prop where
  | refl {t} : Red t t
  | trans {t r s} : Red t r → Red r s → Red t s
  | beta {a b x} : Red (.app (.lam a b) x) (b.subst x 0)
  | pi {a b c d} : Red a c → Red b d → Red (.pi a b) (.pi c d)
  | lam {a b c d} : Red a c → Red b d → Red (.lam a b) (.lam c d)
  | app {f x g y} : Red f g → Red x y → Red (.app f x) (.app g y)

theorem Red.scoped {t r : Term} {d : Nat} (h : Red t r) (ok : t.Scoped d) :
    r.Scoped d := by
  induction h generalizing d with
  | refl => exact ok
  | trans _ _ h₁ h₂ => exact h₂ (h₁ ok)
  | beta => exact Term.Scoped.subst (cut := 0) ok.1.2 ok.2
  | pi _ _ ha hb | lam _ _ ha hb | app _ _ ha hb => exact ⟨ha ok.1, hb ok.2⟩

inductive Conv : Term → Term → Prop where
  | red {t r} : Red t r → Conv t r
  | symm {t r} : Conv t r → Conv r t
  | trans {t r s} : Conv t r → Conv r s → Conv t s

/-- Impredicative Prop, predicative positive sorts. No cumulativity. -/
def piLevel (u v : Nat) : Nat := if v = 0 then 0 else max u v

/-- The head of the local context is the most recent domain, stored in
its *outer* context. Thus reading index `i + 1` raises by `i + 1`, not `i`.
The application rule specifies the result by raw substitution and reduction,
not a callback, an equality oracle, or a supplied derivation for that result. -/
inductive Typing : List Term → Term → Term → Prop where
  | sort {Γ u} : Typing Γ (.sort u) (.sort (u + 1))
  | var {Γ : List Term} {i : Nat} {a : Term} :
      Γ[i]? = some a → Typing Γ (.var (i + 1)) (a.shift (i + 1) 0)
  | closed {Γ t a} : Typing [] t a → Typing Γ t a
  | pi {Γ a b u v} : Typing Γ a (.sort u) → Typing (a :: Γ) b (.sort v) →
      Typing Γ (.pi a b) (.sort (piLevel u v))
  | lam {Γ a b t u} : Typing Γ a (.sort u) → Typing (a :: Γ) t b →
      Typing Γ (.lam a t) (.pi a b)
  | app {Γ a b f x c} : Typing Γ f (.pi a b) → Typing Γ x a →
      Red (b.subst x 0) c → c.Normal → Typing Γ (.app f x) c
  | reduce {Γ t a r} : Typing Γ t a → Red t r → Typing Γ r a
  | convert {Γ t a b u} : Typing Γ t a → Typing Γ b (.sort u) → Conv a b → Typing Γ t b

/-- Scope side condition on an open context only. The empty judgment has
no such hypothesis. -/
def ContextScoped : List Term → Prop
  | [] => True
  | a :: Γ => a.Scoped Γ.length ∧ ContextScoped Γ

private theorem ContextScoped.lookup {Γ : List Term} {i : Nat} {a : Term}
    (ok : ContextScoped Γ) (hit : Γ[i]? = some a) : a.Scoped (Γ.length - (i + 1)) := by
  induction Γ generalizing i with
  | nil => contradiction
  | cons b Γ ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      simpa using ok.1
    | succ i => simpa using ih ok.2 (i := i) hit

theorem Typing.scoped {Γ : List Term} {t a : Term} (deriv : Typing Γ t a)
    (ok : ContextScoped Γ) : t.Scoped Γ.length ∧ a.Scoped Γ.length := by
  induction deriv with
  | sort => exact ⟨trivial, trivial⟩
  | @var Γ i a hit =>
    obtain ⟨bound, _⟩ := List.getElem?_eq_some_iff.mp hit
    refine ⟨⟨Nat.succ_pos _, bound⟩, ?_⟩
    simpa [Nat.sub_add_cancel bound] using (ok.lookup hit).shift (i + 1) 0
  | closed _ ih =>
    obtain ⟨ht, ha⟩ := ih trivial
    exact ⟨ht.mono (Nat.zero_le _), ha.mono (Nat.zero_le _)⟩
  | pi _ _ ha hb =>
    have dom := (ha ok).1
    exact ⟨⟨dom, (hb ⟨dom, ok⟩).1⟩, trivial⟩
  | lam _ _ ha ht =>
    have dom := (ha ok).1
    obtain ⟨body, ty⟩ := ht ⟨dom, ok⟩
    exact ⟨⟨dom, body⟩, dom, ty⟩
  | app _ _ red _ hf hx =>
    obtain ⟨fn, ty⟩ := hf ok
    have arg := (hx ok).1
    exact ⟨⟨fn, arg⟩, red.scoped (Term.Scoped.subst (cut := 0) ty.2 arg)⟩
  | reduce _ red ih => exact ⟨red.scoped (ih ok).1, (ih ok).2⟩
  | convert _ _ _ ht hb => exact ⟨(ht ok).1, (hb ok).1⟩

inductive Kind where
  | defn | thm
  deriving DecidableEq, Repr

/-- Transparent global row. `kind` and `level` remember commit data which
the guest erases. The list of rows is oldest first, unlike the local context. -/
structure Decl where
  kind : Kind
  level : Nat
  target : Term
  witness : Term
  deriving DecidableEq, Repr

structure Certified (d : Decl) : Prop where
  formation : Typing [] d.target (.sort d.level)
  proof : Typing [] d.witness d.target
  proposition : d.kind = .thm → d.level = 0
  targetNormal : d.target.Normal
  witnessNormal : d.witness.Normal

theorem Certified.closed {d : Decl} (h : Certified d) :
    d.witness.Scoped 0 ∧ d.target.Scoped 0 := h.proof.scoped trivial

theorem Certified.theorem_typing {d : Decl} (h : Certified d) (kind : d.kind = .thm) :
    Typing [] d.target (.sort 0) ∧ Typing [] d.witness d.target := by
  exact ⟨h.proposition kind ▸ h.formation, h.proof⟩

/-- The empty table and checked extensions are the only sources of rows. -/
inductive Checked : List Decl → Prop where
  | empty : Checked []
  | snoc {ds d} : Checked ds → Certified d → Checked (ds ++ [d])

theorem Checked.mem {ds : List Decl} {d : Decl} (h : Checked ds) (mem : d ∈ ds) :
    Certified d := by
  induction h with
  | empty => contradiction
  | snoc _ new ih =>
    rcases List.mem_append.mp mem with old | last
    · exact ih old
    · obtain rfl := List.mem_singleton.mp last
      exact new

theorem Checked.slot {ds : List Decl} {i : Nat} (h : Checked ds)
    (pos : 0 < i) (le : i ≤ ds.length) : ∃ d, ds[i-1]? = some d ∧ Certified d := by
  have lt : i - 1 < ds.length := by omega
  exact ⟨_, List.getElem?_eq_getElem lt, h.mem (List.getElem_mem lt)⟩

end FormLang.Stage2.TermKernel
