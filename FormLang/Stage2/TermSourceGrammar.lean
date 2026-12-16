import FormLang.Stage2.TermSourceLex

/-!
Concrete grammar for `bootstrap/parse.form`. The unconsumed suffix is an
index of the judgment. A suffix starts with the accumulated left operand,
so an application grows on the left, an arrow nests on the right, and a
binder is never an unparenthesized argument. No name lookup occurs here.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

abbrev Tape := List Token

inductive Expr where
  | ident (name : Bytes)
  | sort (level : Nat)
  | reflect (which : Nat)
  | paren (inner : Expr)
  | app (fn arg : Expr)
  | bind (lambda : Bool) (name : Option Bytes) (domain body : Expr)
  deriving Repr

/-- Exactly the `peak` updated at `paren_done`, `apply` and `wrap`.
A reflection expansion, regardless of size, is one surface atom. -/
def Expr.depth : Expr → Nat
  | .paren t => t.depth + 1
  | .app a b | .bind _ _ a b => max a.depth b.depth + 1
  | _ => 0

structure Row where
  kind : Kind
  name : Bytes
  target : Expr
  witness : Expr
  deriving Repr

inductive Next where
  | stop | apply | arrow (tail : Tape)

def follows : Tape → Next
  | ⟨.arrow, _⟩ :: tail => .arrow tail
  | ⟨.lpar, true⟩ :: _ | ⟨.ident _, true⟩ :: _
  | ⟨.sort _, true⟩ :: _ | ⟨.reflect _, true⟩ :: _ => .apply
  | _ => .stop

/-- Chained `(x : A) (y : B)` reuses the same binder keyword. The
synthesized keyword's spacing is immaterial at the start of a term. -/
inductive BodyStart : Bool → Tape → Tape → Prop where
  | more {k gap ts} : BodyStart k (⟨.lpar,gap⟩ :: ts) (⟨.binder k,false⟩ :: ⟨.lpar,gap⟩ :: ts)
  | pi {gap ts} : BodyStart false (⟨.comma,gap⟩ :: ts) ts
  | lam {gap ts} : BodyStart true (⟨.maps,gap⟩ :: ts) ts

inductive Goal where
  | atom | term | suffix (fn : Expr)

inductive Reads : Goal → Tape → Expr → Tape → Prop where
  | ident {n g ts} : Reads .atom (⟨.ident n,g⟩ :: ts) (.ident n) ts
  | sort {u g ts} : Reads .atom (⟨.sort u,g⟩ :: ts) (.sort u) ts
  | reflect {i g ts} : Reads .atom (⟨.reflect i,g⟩ :: ts) (.reflect i) ts
  | paren {ts t rest l r} : Reads .term ts t (⟨.rpar,r⟩ :: rest) →
      Reads .atom (⟨.lpar,l⟩ :: ts) (.paren t) rest
  | done {ts f} : follows ts = .stop → Reads (.suffix f) ts f ts
  | app {ts f x mid t rest} : follows ts = .apply → Reads .atom ts x mid →
      Reads (.suffix (.app f x)) mid t rest → Reads (.suffix f) ts t rest
  | arrow {g ts a b rest} : Reads .term ts b rest →
      Reads (.suffix a) (⟨.arrow,g⟩ :: ts) (.bind false none a b) rest
  | plain {ts a mid t rest} : Reads .atom ts a mid → Reads (.suffix a) mid t rest →
      Reads .term ts t rest
  | binder {ts a mid k n start b rest g l x c r} :
      Reads .term ts a (⟨.rpar,r⟩ :: mid) → BodyStart k mid start → Reads .term start b rest →
      Reads .term (⟨.binder k,g⟩ :: ⟨.lpar,l⟩ :: ⟨.ident n,x⟩ :: ⟨.colon,c⟩ :: ts)
        (.bind k (some n) a b) rest

inductive Separator : Kind → Tape → Tape → Prop where
  | defn {g ts} : Separator .defn (⟨.assign,g⟩ :: ts) ts
  | thm {g h ts} : Separator .thm (⟨.byKw,g⟩ :: ⟨.termKw,h⟩ :: ts) ts

/-- One declaration occupies the entire line. The target and witness have
separate depth bounds; neither can leave stray tokens. -/
inductive Line : Bytes → Row → Prop where
  | mk {line k n d x c ts a mid start b} :
      Tokens false line (⟨.decl k,d⟩ :: ⟨.ident n,x⟩ :: ⟨.colon,c⟩ :: ts) →
      Reads .term ts a mid → Separator k mid start → Reads .term start b [] →
      a.depth ≤ 128 → b.depth ≤ 128 → Line line ⟨k,n,a,b⟩

theorem Line.spelled {line row} (ok : Line line row) : Spelled line row.name := by
  cases ok with
  | mk tokens _ _ _ _ _ => exact tokens.spelled (.tail _ (.head _))

/-! ## Executable recursive descent -/
private abbrev Reader := Tape → Option (Expr × Tape)

private def atom (sub : Reader) (input : Tape) : Option (Expr × Tape) :=
  match input with
  | ⟨.ident n,_⟩ :: ts => some (.ident n, ts)
  | ⟨.sort u,_⟩ :: ts => some (.sort u, ts)
  | ⟨.reflect i,_⟩ :: ts => some (.reflect i, ts)
  | ⟨.lpar,_⟩ :: ts => do
    let (t, ⟨.rpar,_⟩ :: rest) ← sub ts | none
    return (.paren t, rest)
  | _ => none

private def suffix (sub : Reader) (left : Nat) (f : Expr) (ts : Tape) : Option (Expr × Tape) :=
  match follows ts with
  | .stop => some (f, ts)
  | .arrow tail => (sub tail).map fun (b, rest) => (.bind false none f b, rest)
  | .apply =>
    match left with
    | 0 => none
    | more+1 => do
      let (x, mid) ← atom sub ts
      suffix sub more (.app f x) mid

private def nextBody (k : Bool) (ts : Tape) : Option Tape :=
  match k, ts with
  | _, ⟨.lpar,_⟩ :: _ => some (⟨.binder k,false⟩ :: ts)
  | false, ⟨.comma,_⟩ :: rest | true, ⟨.maps,_⟩ :: rest => some rest
  | _, _ => none

private def binder (sub : Reader) (k : Bool) (input : Tape) : Option (Expr × Tape) :=
  match input with
  | ⟨.lpar,_⟩ :: ⟨.ident n,_⟩ :: ⟨.colon,_⟩ :: ts => do
    let (a, ⟨.rpar,_⟩ :: mid) ← sub ts | none
    let start ← nextBody k mid
    let (b, rest) ← sub start
    return (.bind k (some n) a b, rest)
  | _ => none

private def binderAt : Tape → Option (Bool × Tape)
  | ⟨.binder k,_⟩ :: ts => some (k, ts)
  | _ => none

/-- The stack has the declaration continuation plus at most 128 nested
frames. At budget `n+1` there is room for an atom and `n` more levels. -/
private def term : Nat → Reader
  | 0 => fun _ => none
  | n+1 => fun ts =>
    match binderAt ts with
    | some (k, tail) => binder (term n) k tail
    | none => do
      let (a, mid) ← atom (term n) ts
      suffix (term n) n a mid

private def witness (k : Kind) (ts : Tape) : Option Tape :=
  match k, ts with
  | .defn, ⟨.assign,_⟩ :: rest | .thm, ⟨.byKw,_⟩ :: ⟨.termKw,_⟩ :: rest => some rest
  | _, _ => none

def readLine (line : Bytes) : Option Row := do
  let ⟨.decl k,_⟩ :: ⟨.ident n,_⟩ :: ⟨.colon,_⟩ :: ts ← lex line | none
  let (a, mid) ← term 129 ts
  let start ← witness k mid
  let (b, []) ← term 129 start | none
  if a.depth ≤ 128 ∧ b.depth ≤ 128 then some ⟨k,n,a,b⟩ else none

/-! ## Reader correctness -/
private theorem nextBody_iff {k ts start} : nextBody k ts = some start ↔ BodyStart k ts start := by
  constructor
  · unfold nextBody
    intro h
    split at h <;> cases h <;> constructor
  · intro h
    cases h <;> rfl

private theorem witness_iff {k ts start} : witness k ts = some start ↔ Separator k ts start := by
  constructor
  · unfold witness
    intro h
    split at h <;> cases h <;> constructor
  · intro h
    cases h <;> rfl

private def Sound (sub : Reader) := ∀ {ts t rest}, sub ts = some (t, rest) → Reads .term ts t rest

private theorem atom_sound {sub : Reader} (ih : Sound sub) {ts t rest}
    (ok : atom sub ts = some (t, rest)) : Reads .atom ts t rest := by
  unfold atom at ok
  split at ok
  · cases ok; exact .ident
  · cases ok; exact .sort
  · cases ok; exact .reflect
  · obtain ⟨_, parsed, eq⟩ := Option.bind_eq_some_iff.mp ok
    split at eq <;> try contradiction
    cases eq
    exact .paren (ih parsed)
  · contradiction

private theorem suffix_sound {sub : Reader} (ih : Sound sub) {left f ts t rest}
    (ok : suffix sub left f ts = some (t, rest)) : Reads (.suffix f) ts t rest := by
  induction left generalizing f ts with
  | zero | succ =>
    rw [suffix] at ok
    split at ok
    · cases ok; exact .done ‹_›
    · rename_i tail arrow
      obtain ⟨⟨_,_⟩, parsed, eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      unfold follows at arrow
      split at arrow <;> cases arrow
      exact .arrow (ih parsed)
    · first
      | contradiction
      | rename_i _ rec _ more
        obtain ⟨⟨_,_⟩, parsed, eq⟩ := Option.bind_eq_some_iff.mp ok
        exact .app more (atom_sound ih parsed) (rec eq)

private theorem binder_sound {sub : Reader} (ih : Sound sub) {k ts t rest}
    (ok : binder sub k ts = some (t, rest)) (gap : Bool) :
    Reads .term (⟨.binder k,gap⟩ :: ts) t rest := by
  unfold binder at ok
  split at ok <;> try contradiction
  obtain ⟨_, dom, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨_, header, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨_,_⟩, body, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases eq
  exact .binder (ih dom) (nextBody_iff.mp header) (ih body)

private theorem term_sound (fuel : Nat) : Sound (term fuel) := by
  induction fuel with
  | zero => intro ts t rest ok; contradiction
  | succ n ih =>
    intro ts t rest ok
    simp only [term] at ok
    split at ok
    · rename_i k tail hit
      unfold binderAt at hit
      split at hit <;> cases hit
      exact binder_sound ih ok _
    · obtain ⟨⟨_,_⟩, parsed, suffixOK⟩ := Option.bind_eq_some_iff.mp ok
      exact .plain (atom_sound ih parsed) (suffix_sound ih suffixOK)

theorem readLine_sound {line row} (ok : readLine line = some row) : Line line row := by
  unfold readLine at ok
  obtain ⟨_, tokens, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  obtain ⟨⟨_,_⟩, target, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, sep, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, body, ok⟩ := Option.bind_eq_some_iff.mp ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i bounded
  cases ok
  exact .mk (lex_iff.mp tokens) (term_sound _ target) (witness_iff.mp sep) (term_sound _ body)
    bounded.1 bounded.2

private theorem Reads.not_binder {ts t rest} (ok : Reads .atom ts t rest) : binderAt ts = none := by
  cases ok <;> rfl

private def Goal.lower : Goal → Nat
  | .suffix f => f.depth
  | _ => 0

private theorem Reads.depth {g ts t rest} (ok : Reads g ts t rest) : g.lower ≤ t.depth := by
  induction ok <;> simp only [Goal.lower, Expr.depth] at * <;> omega

private def Complete (goal : Goal) (ts : Tape) (t : Expr) (rest : Tape) : Prop :=
  ∀ n, t.depth ≤ n → match goal with
  | .term => term (n+1) ts = some (t, rest)
  | .atom => atom (term n) ts = some (t, rest)
  | .suffix f => ∀ left, t.depth ≤ f.depth + left → suffix (term n) left f ts = some (t, rest)

/-- Every additional application grows the left depth by at least one.
Thus the application-loop fuel, like the stack fuel, is implied by `peak`. -/
private theorem Reads.complete {g ts t rest} (ok : Reads g ts t rest) : Complete g ts t rest := by
  induction ok with
  | ident | sort | reflect => intro _ _; rfl
  | paren _ ih =>
    intro n bound
    simp only [Expr.depth] at bound
    cases n with
    | zero => omega
    | succ m =>
      simp only [Complete] at ih
      have h := ih m (Nat.le_of_succ_le_succ bound)
      simp [atom, h]
  | done stop =>
    intro n _ left _
    rw [suffix.eq_def, stop]
  | app more _ tail first rec =>
    intro n bound left room
    have less := tail.depth
    simp only [Goal.lower, Expr.depth] at less
    cases left with
    | zero => omega
    | succ k =>
      simp only [Complete] at first rec
      have h := first n (by omega)
      rw [suffix, more]
      simp [h]
      exact rec n bound k (by simp only [Expr.depth]; omega)
  | arrow _ ih =>
    intro n bound left _
    simp only [Expr.depth] at bound
    cases n with
    | zero => omega
    | succ m =>
      simp only [Complete] at ih
      have h := ih m (by omega)
      rw [suffix.eq_def]
      simp [follows, h]
  | plain a tail first rec =>
    intro n bound
    have less := tail.depth
    simp only [Goal.lower] at less
    simp only [Complete] at first rec
    have h := first n (Nat.le_trans less bound)
    simp [term, a.not_binder, h, rec n bound n (by omega)]
  | binder _ sep _ dom body =>
    intro n bound
    simp only [Expr.depth] at bound
    cases n with
    | zero => omega
    | succ m =>
      simp only [Complete] at dom body
      have d := dom m (by omega)
      have b := body m (by omega)
      change term (m+1+1) _ = _
      rw [term]
      simp [binderAt, TermSource.binder, d, nextBody_iff.mpr sep, b]

theorem readLine_iff {line row} : readLine line = some row ↔ Line line row := by
  refine ⟨readLine_sound, ?_⟩
  intro h
  cases h with
  | mk tokens target sep body ha hb =>
    have a := target.complete 128 ha
    have b := body.complete 128 hb
    simp [readLine, lex_iff.mpr tokens, a, witness_iff.mpr sep, b, ha, hb]

end FormLang.Stage2.TermSource
