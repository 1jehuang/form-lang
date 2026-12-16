import FormLang.Stage2.TermSourceGrammar

/-!
From surface syntax to the postfix action stream of `bootstrap/parse.form`.
Globals are in declaration order. The local stack has its nearest binder at
its head, including unnamed arrows. Lookups use whole byte strings rather
than trie addresses. A quotation callback gets exactly the token's selector.

The bounded writer charges *before* retaining a chunk, including an entire
quotation. This models successful output and rejection, not partial output
or the diagnostic chosen if several errors occur together.
-/
namespace FormLang.Stage2.TermSource
open TermKernel

abbrev Globals := List Bytes
abbrev Scope := List (Option Bytes)
abbrev Expand := Nat → Option (List Nat)

/-- Zero-based first occurrence. Both kinds of wire reference add one. -/
def First {α : Type} (xs : List α) (x : α) (i : Nat) : Prop :=
  ∃ h : i < xs.length, xs[i] = x ∧ ∀ j (_ : j < i), xs[j] ≠ x

theorem First.get {α : Type} {xs : List α} {x i} (hit : First xs x i) : xs[i]? = some x := by
  obtain ⟨h, eq, _⟩ := hit
  exact List.getElem?_eq_some_iff.mpr ⟨h, eq⟩

inductive Resolves (globals : Globals) (scope : Scope) (name : Bytes) : List Nat → Prop where
  | bound {i} : First scope (some name) i → Resolves globals scope name [1,i+1]
  | global {i} : some name ∉ scope → First globals name i → Resolves globals scope name [2,i+1]

def resolve (globals : Globals) (scope : Scope) (name : Bytes) : Option (List Nat) :=
  match scope.idxOf? (some name) with
  | some i => some [1,i+1]
  | none => (globals.idxOf? name).map fun i => [2,i+1]

section
variable {g : Globals} {s : Scope} {n : Bytes} {ws : List Nat}

theorem resolve_iff : resolve g s n = some ws ↔ Resolves g s n ws := by
  unfold resolve
  constructor
  · intro ok
    split at ok
    · cases ok; exact .bound (List.idxOf?_eq_some_iff.mp ‹_›)
    · obtain ⟨_, hit, rfl⟩ := Option.map_eq_some_iff.mp ok
      exact .global (List.idxOf?_eq_none_iff.mp ‹_›) (List.idxOf?_eq_some_iff.mp hit)
  · intro ok
    cases ok with
    | bound hit => rw [List.idxOf?_eq_some_iff.mpr hit]
    | global miss hit => rw [List.idxOf?_eq_none_iff.mpr miss, List.idxOf?_eq_some_iff.mpr hit]; rfl

theorem resolve_none_iff : resolve g s n = none ↔ some n ∉ s ∧ n ∉ g := by
  cases h : s.idxOf? (some n) with
  | none => simp [resolve, h, List.idxOf?_eq_none_iff.mp h]
  | some i =>
    have found := List.mem_of_getElem? (First.get (List.idxOf?_eq_some_iff.mp h))
    simp [resolve, h, found]

theorem resolve_shadow (g : Globals) (s : Scope) (n : Bytes) :
    resolve g (some n :: s) n = some [1,1] := by
  simp [resolve, List.idxOf?_cons]

/-- A new anonymous binder shifts a bound index, not a global index. -/
theorem resolve_arrow : resolve g (none :: s) n =
    (resolve g s n).map (fun xs => match xs with | [1,i] => [1,i+1] | _ => xs) := by
  simp only [resolve, List.idxOf?_cons, Option.none_beq_some, Bool.false_eq_true, ↓reduceIte]
  cases s.idxOf? (some n) <;> cases g.idxOf? n <;> rfl

end

/-- The two structural guarantees needed to count declarations, not a
hypothesis that the expansion typechecks or represents the desired data. -/
structure ExpansionOK (expand : Expand) : Prop where
  aligned : ∀ {i ws}, expand i = some ws → ws.length % 2 = 0
  commits : ∀ {i ws}, expand i = some ws → ∀ post, TermKernel.commits (ws ++ post) = TermKernel.commits post

def closeOp (lambda : Bool) : Nat := if lambda then 5 else 4

def commitOp : Kind → Nat
  | .defn => 7
  | .thm => 8

/-- Grammar-directed action construction. The domain is outside the new
binder. Both application operands and both declaration terms have the same
incoming scope. Parentheses affect depth and grouping but emit no actions. -/
inductive Emits (expand : Expand) (globals : Globals) : Scope → Expr → List Nat → Prop where
  | ident {s n ws} : Resolves globals s n ws → Emits expand globals s (.ident n) ws
  | sort {s u} : Emits expand globals s (.sort u) [0,u]
  | reflect {s i ws} : expand i = some ws → Emits expand globals s (.reflect i) ws
  | paren {s e ws} : Emits expand globals s e ws → Emits expand globals s (.paren e) ws
  | app {s f x a b} : Emits expand globals s f a → Emits expand globals s x b →
      Emits expand globals s (.app f x) (a ++ b ++ [6,0])
  | bind {s k name dom body a b} : Emits expand globals s dom a →
      Emits expand globals (name :: s) body b →
      Emits expand globals s (.bind k name dom body) (a ++ [3,0] ++ b ++ [closeOp k,0])

inductive Declares (expand : Expand) (globals : Globals) (row : Row) : List Nat → Prop where
  | mk {a b} : Emits expand globals [] row.target a → Emits expand globals [] row.witness b →
      Declares expand globals row (a ++ b ++ [commitOp row.kind,0])

variable {g : Globals} {s : Scope} {ws : List Nat}
variable {expand : Expand} {e : Expr} {row : Row}

theorem Emits.aligned (h : Emits expand g s e ws) (q : ExpansionOK expand) : ws.length % 2 = 0 := by
  induction h with
  | ident hit => cases hit <;> simp
  | sort => simp
  | reflect ok => exact q.aligned ok
  | paren _ ih => exact ih
  | app | bind => simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem Emits.commits (h : Emits expand g s e ws) (q : ExpansionOK expand) (post : List Nat) :
    TermKernel.commits (ws ++ post) = TermKernel.commits post := by
  induction h generalizing post with
  | ident hit => cases hit <;> rfl
  | sort => rfl
  | reflect ok => exact q.commits ok post
  | paren _ ih => exact ih post
  | app _ _ f x => simp only [List.append_assoc, f, x]; rfl
  | @bind _ k _ _ _ _ _ _ _ dom body =>
    simp only [List.append_assoc, dom, List.cons_append, List.nil_append, TermKernel.commits,
      emitted, body]
    cases k <;> rfl

theorem Declares.aligned (h : Declares expand g row ws) (q : ExpansionOK expand) :
    ws.length % 2 = 0 := by
  cases h with
  | mk a b =>
    have := a.aligned q
    have := b.aligned q
    simp only [List.length_append, List.length_cons, List.length_nil]
    omega

theorem Declares.commits (h : Declares expand g row ws) (q : ExpansionOK expand) (post : List Nat) :
    TermKernel.commits (ws ++ post) = row.kind :: TermKernel.commits post := by
  cases h with
  | mk a b =>
    simp only [List.append_assoc, a.commits q, b.commits q]
    cases row.kind <;> rfl

/-! ## Bounded action writer -/

/-- All lengths here are in words. `rev` is in reverse word order. -/
structure Buffer where
  free : Nat
  rev : List Nat

def Buffer.add (b : Buffer) (xs : List Nat) : Buffer :=
  ⟨b.free - xs.length, xs.reverse ++ b.rev⟩

theorem Buffer.add_append (b : Buffer) (xs ys : List Nat) :
    b.add (xs ++ ys) = (b.add xs).add ys := by
  simp [Buffer.add, Nat.sub_sub, List.append_assoc]

abbrev Writer := Buffer → Option Buffer

def send (xs : List Nat) : Writer := fun b =>
  if xs.length ≤ b.free then some (b.add xs) else none

def sendOpt (xs : Option (List Nat)) : Writer := fun b => xs.bind fun ws => send ws b

def chain (left right : Writer) : Writer := fun b => (left b).bind right

local infixl:60 " >>>> " => chain

def emit (expand : Expand) (g : Globals) : Scope → Expr → Writer
  | s, .ident name => sendOpt (resolve g s name)
  | _, .sort u => send [0,u]
  | _, .reflect i => fun b => sendOpt (expand i) b
  | s, .paren a => emit expand g s a
  | s, .app f x => emit expand g s f >>>> emit expand g s x >>>> send [6,0]
  | s, .bind k name a b => emit expand g s a >>>> send [3,0] >>>>
      emit expand g (name :: s) b >>>> send [closeOp k,0]

def declare (expand : Expand) (g : Globals) (r : Row) : Writer :=
  emit expand g [] r.target >>>> emit expand g [] r.witness >>>> send [commitOp r.kind,0]

/-- The same writer must work for every initial buffer, with no dropped
prefix, and exactly when there is room for all the words. -/
def Writes (w : Writer) (spec : List Nat → Prop) : Prop :=
  ∀ b c, w b = some c ↔ ∃ xs, spec xs ∧ xs.length ≤ b.free ∧ c = b.add xs

private def Join (p q : List Nat → Prop) (ws : List Nat) : Prop :=
  ∃ xs ys, p xs ∧ q ys ∧ ws = xs ++ ys

private theorem Writes.chain {f g : Writer} {p q : List Nat → Prop}
    (left : Writes f p) (right : Writes g q) : Writes (f >>>> g) (Join p q) := by
  intro b c
  rw [TermSource.chain, Option.bind_eq_some_iff]
  constructor
  · rintro ⟨mid, l, r⟩
    obtain ⟨xs, a, le, rfl⟩ := (left _ _).mp l
    obtain ⟨ys, d, room, rfl⟩ := (right _ _).mp r
    change ys.length ≤ b.free - xs.length at room
    exact ⟨_, ⟨xs, ys, a, d, rfl⟩, by rw [List.length_append]; omega, (b.add_append xs ys).symm⟩
  · rintro ⟨_, ⟨xs, ys, a, d, rfl⟩, room, rfl⟩
    rw [List.length_append] at room
    refine ⟨b.add xs, (left _ _).mpr ⟨_,a,by omega,rfl⟩, (right _ _).mpr ⟨_,d,?_,b.add_append xs ys⟩⟩
    change ys.length ≤ b.free - xs.length
    omega

private theorem Writes.convert {f : Writer} {p q : List Nat → Prop}
    (w : Writes f p) (eq : ∀ xs, p xs ↔ q xs) : Writes f q := by
  rwa [show q = p from funext fun xs => propext (eq xs).symm]

private theorem send_exact (xs : List Nat) : Writes (send xs) (· = xs) := by
  intro b c
  by_cases h : xs.length ≤ b.free <;> simp [send, h, eq_comm]

private theorem sendOpt_exact (xs : Option (List Nat)) : Writes (sendOpt xs) (xs = some ·) := by
  cases xs with
  | none => intro b c; simp [sendOpt]
  | some xs => exact (send_exact xs).convert (by simp [eq_comm])

theorem emit_exact (expand : Expand) (g : Globals) (s : Scope) (e : Expr) :
    Writes (emit expand g s e) (Emits expand g s e) := by
  induction e generalizing s with
  | ident n =>
    apply (sendOpt_exact (resolve g s n)).convert
    intro ws
    rw [resolve_iff]
    exact ⟨.ident, by intro h; cases h; assumption⟩
  | sort u =>
    apply (send_exact [0,u]).convert
    exact fun _ => ⟨by rintro rfl; exact .sort, by intro h; cases h; rfl⟩
  | reflect i =>
    apply (sendOpt_exact (expand i)).convert
    exact fun _ => ⟨.reflect, by intro h; cases h; assumption⟩
  | paren t ih =>
    apply (ih s).convert
    exact fun _ => ⟨.paren, by intro h; cases h; assumption⟩
  | app _ _ f x =>
    apply (((f s).chain (x s)).chain (send_exact [6,0])).convert
    intro ws
    constructor
    · rintro ⟨_, _, ⟨_, _, a, b, rfl⟩, rfl, rfl⟩; exact .app a b
    · intro h; cases h; exact ⟨_, _, ⟨_, _, ‹_›, ‹_›, rfl⟩, rfl, rfl⟩
  | bind k name _ _ dom body =>
    apply ((((dom s).chain (send_exact [3,0])).chain (body (name :: s))).chain
      (send_exact [closeOp k,0])).convert
    intro ws
    constructor
    · rintro ⟨_, _, ⟨_, _, ⟨_, _, a, rfl, rfl⟩, b, rfl⟩, rfl, rfl⟩; exact .bind a b
    · intro h; cases h; exact ⟨_, _, ⟨_, _, ⟨_, _, ‹_›, rfl, rfl⟩, ‹_›, rfl⟩, rfl, rfl⟩

theorem declare_exact (expand : Expand) (g : Globals) (r : Row) :
    Writes (declare expand g r) (Declares expand g r) := by
  apply (((emit_exact expand g [] r.target).chain (emit_exact expand g [] r.witness)).chain
    (send_exact [commitOp r.kind,0])).convert
  intro ws
  constructor
  · rintro ⟨_, _, ⟨_, _, a, b, rfl⟩, rfl, rfl⟩; exact .mk a b
  · intro h; cases h; exact ⟨_, _, ⟨_, _, ‹_›, ‹_›, rfl⟩, rfl, rfl⟩

end FormLang.Stage2.TermSource
