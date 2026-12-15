import FormLang.Stage2.TermRulesRewrite

/-!
One decoded action of `bootstrap/term.form`. Only the active segment is
accessible. Each suspended segment is stored with its domain, so restoring
a binder also restores the old floor. Both lists have the top at the head.
In contrast, the global table is in declaration order.

Comparisons operate on represented normal syntax, not addresses. A bridge
from the guest must establish that equal pointers denote equal syntax and
that rewrites return the indicated values. Heap allocation, interning, memo,
GC, the continuation stack and the physical fuel meter are not modeled here.
-/
namespace FormLang.Stage2.TermKernel

structure Entry where
  term : Term
  type : Term
  deriving DecidableEq, Repr

structure Binder where
  domain : Term
  level : Nat
  saved : List Entry
  deriving DecidableEq, Repr

structure State where
  globals : List Decl
  binders : List Binder
  stack : List Entry
  deriving DecidableEq, Repr

def initial : State := ⟨[], [], []⟩

def domains (bs : List Binder) : List Term := bs.map Binder.domain

/-- Decoded `floor` and `sp` as word offsets, with two words per operand. -/
def State.floor (s : State) : Nat :=
  100000 + 2 * (s.binders.map fun b => b.saved.length).sum

def State.sp (s : State) : Nat := s.floor + 2 * s.stack.length

def State.push (s : State) (e : Entry) : State := { s with stack := e :: s.stack }

def State.bind (s : State) : Option State :=
  match s.stack with
  | ⟨a, .sort u⟩ :: rest =>
    if s.binders.length < 8192 then some ⟨s.globals, ⟨a,u,rest⟩ :: s.binders, []⟩ else none
  | _ => none

def State.closePi (s : State) : Option State :=
  match s.binders, s.stack with
  | b :: bs, [⟨body, .sort v⟩] =>
    some ⟨s.globals, bs, ⟨.pi b.domain body, .sort (piLevel b.level v)⟩ :: b.saved⟩
  | _, _ => none

def State.closeLam (s : State) : Option State :=
  match s.binders, s.stack with
  | b :: bs, [⟨body, ty⟩] =>
    some ⟨s.globals, bs, ⟨.lam b.domain body, .pi b.domain ty⟩ :: b.saved⟩
  | _, _ => none

def State.apply (s : State) (fuel : Nat) : Option State :=
  match s.stack with
  | ⟨x, ty⟩ :: ⟨f, .pi a b⟩ :: rest =>
    if ty.same a then do
      let r ← Term.applyNF fuel f x
      let c ← Term.rewrite fuel x 0 b
      return { s with stack := ⟨r,c⟩ :: rest }
    else none
  | _ => none

def State.commit (s : State) (kind : Kind) : Option State :=
  match s.binders, s.stack with
  | [], [⟨t, ty⟩, ⟨a, .sort u⟩] =>
    if s.globals.length < 16384 ∧ (kind = .thm → u = 0) ∧ ty.same a then
      some ⟨s.globals ++ [⟨kind, u, a, t⟩], [], []⟩
    else none
  | _, _ => none

/-- The only arguments are opcode and operand. Patterns exclude index zero,
nonzero operands on commands 3 through 8, and internal opcode 9. -/
def dispatch (fuel : Nat) (s : State) : Nat → Nat → Option State
  | 0, u =>
    if u ≤ 31 then some (s.push ⟨.sort u, .sort (u+1)⟩) else none
  | 1, i+1 =>
    if i+1 ≤ 8192 then do
      let b ← s.binders[i]?
      return s.push ⟨.var (i+1), b.domain.shift (i+1) 0⟩
    else none
  | 2, i+1 => do
    let d ← s.globals[i]?
    return s.push ⟨d.witness, d.target⟩
  | 3, 0 => s.bind
  | 4, 0 => s.closePi
  | 5, 0 => s.closeLam
  | 6, 0 => s.apply fuel
  | 7, 0 => s.commit .defn
  | 8, 0 => s.commit .thm
  | _, _ => none

/-- The watermark is tested before reading each pair, even one which pops. -/
def step (fuel : Nat) (s : State) (op arg : Nat) : Option State :=
  if s.sp ≤ 524282 then dispatch fuel s op arg else none

/-! ## Invariant in the respective contexts of all the suspended operands -/

structure Entry.Valid (Γ : List Term) (e : Entry) : Prop where
  typing : Typing Γ e.term e.type
  normal : e.term.Normal
  typeNormal : e.type.Normal

def StackValid (Γ : List Term) : List Entry → Prop
  | [] => True
  | e :: es => e.Valid Γ ∧ StackValid Γ es

def BindersValid : List Binder → Prop
  | [] => True
  | b :: bs =>
    Typing (domains bs) b.domain (.sort b.level) ∧ b.domain.Normal ∧
    StackValid (domains bs) b.saved ∧ BindersValid bs

structure State.Valid (s : State) : Prop where
  checked : Checked s.globals
  binders : BindersValid s.binders
  stack : StackValid (domains s.binders) s.stack

theorem initial_valid : initial.Valid := ⟨.empty, trivial, trivial⟩

theorem BindersValid.scoped {bs : List Binder} (ok : BindersValid bs) :
    ContextScoped (domains bs) := by
  induction bs with
  | nil => trivial
  | cons b bs ih =>
    have older := ih ok.2.2.2
    exact ⟨(ok.1.scoped older).1, older⟩

private theorem BindersValid.normal {bs : List Binder} {b : Binder} (ok : BindersValid bs)
    (mem : b ∈ bs) : b.domain.Normal := by
  induction bs with
  | nil => contradiction
  | cons _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | m
    · exact ok.2.1
    · exact ih ok.2.2.2 m

/-- Independent accounting of commit opcodes. An accepted sequence can
neither silently drop a declaration nor upgrade a definition to a theorem. -/
def emitted : Nat → List Kind
  | 7 => [.defn]
  | 8 => [.thm]
  | _ => []

/-- A valid result with the old table literally unchanged as a prefix,
and precisely the specified kinds of new declarations. -/
structure Progress (s t : State) (kinds : List Kind) : Prop where
  valid : t.Valid
  extension : ∃ more, t.globals = s.globals ++ more ∧ more.map Decl.kind = kinds

variable {s t u : State} {fuel op arg : Nat}

theorem Progress.keep (ok : t.Valid) (eq : t.globals = s.globals) : Progress s t [] :=
  ⟨ok, [], by simpa using eq, rfl⟩

theorem Progress.trans {ks ls : List Kind} (p : Progress s t ks) (q : Progress t u ls) :
    Progress s u (ks ++ ls) := by
  obtain ⟨a,ha,ka⟩ := p.extension
  obtain ⟨b,hb,kb⟩ := q.extension
  exact ⟨q.valid, a ++ b, by rw [hb, ha, List.append_assoc], by rw [List.map_append, ka, kb]⟩

private theorem State.Valid.push {e : Entry} (v : s.Valid) (ok : e.Valid (domains s.binders)) :
    Progress s (s.push e) [] := .keep ⟨v.checked, v.binders, ok, v.stack⟩ rfl

private theorem bind_sound (v : s.Valid) (ok : s.bind = some t) : Progress s t [] := by
  unfold State.bind at ok
  split at ok <;> try contradiction
  rename_i a level rest stack
  split at ok <;> try contradiction
  cases ok
  have operands := v.stack
  rw [stack] at operands
  exact .keep ⟨v.checked, ⟨operands.1.typing, operands.1.normal, operands.2, v.binders⟩, trivial⟩ rfl

private theorem closePi_sound (v : s.Valid) (ok : s.closePi = some t) : Progress s t [] := by
  unfold State.closePi at ok
  split at ok <;> try contradiction
  rename_i b bs body level ctx stack
  cases ok
  have frames := v.binders
  have operands := v.stack
  rw [ctx] at frames operands
  rw [stack] at operands
  obtain ⟨dom,normal,saved,older⟩ := frames
  exact .keep ⟨v.checked, older, ⟨.pi dom operands.1.typing, ⟨normal, operands.1.normal⟩, trivial⟩,
    saved⟩ rfl

private theorem closeLam_sound (v : s.Valid) (ok : s.closeLam = some t) : Progress s t [] := by
  unfold State.closeLam at ok
  split at ok <;> try contradiction
  rename_i b bs body ty ctx stack
  cases ok
  have frames := v.binders
  have operands := v.stack
  rw [ctx] at frames operands
  rw [stack] at operands
  obtain ⟨dom,normal,saved,older⟩ := frames
  exact .keep ⟨v.checked, older, ⟨.lam dom operands.1.typing, ⟨normal, operands.1.normal⟩,
    ⟨normal, operands.1.typeNormal⟩⟩, saved⟩ rfl

private theorem apply_sound (v : s.Valid) (ok : s.apply fuel = some t) : Progress s t [] := by
  unfold State.apply at ok
  split at ok <;> try contradiction
  rename_i x ty f a b rest stack
  split at ok <;> try contradiction
  rename_i same
  cases Term.same_iff.mp same
  obtain ⟨r, app, restOK⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨c, sub, eq⟩ := Option.bind_eq_some_iff.mp restOK
  cases eq
  have operands := v.stack
  rw [stack] at operands
  obtain ⟨arg, fn, saved⟩ := operands
  obtain ⟨step, nr⟩ := Term.applyNF_sound fn.normal arg.normal app
  obtain ⟨red, nc⟩ := Term.rewrite_sound fn.typeNormal.2 arg.normal sub
  have typed := Typing.reduce (.app fn.typing arg.typing red nc) step
  exact .keep ⟨v.checked, v.binders, ⟨typed, nr, nc⟩, saved⟩ rfl

private theorem commit_sound {kind : Kind} (v : s.Valid) (ok : s.commit kind = some t) :
    Progress s t [kind] := by
  unfold State.commit at ok
  split at ok <;> try contradiction
  rename_i value ty target level ctx stack
  split at ok <;> try contradiction
  rename_i guard
  cases ok
  have operands := v.stack
  rw [ctx, stack] at operands
  obtain ⟨w, a, _⟩ := operands
  have proof := Typing.convert w.typing a.typing (Term.same_sound guard.2.2)
  have row : Certified ⟨kind, level, target, value⟩ :=
    ⟨a.typing, proof, guard.2.1, a.normal, w.normal⟩
  exact ⟨⟨.snoc v.checked row, trivial, trivial⟩, [_], rfl, rfl⟩

/-- One successful raw pair preserves typing, normality, binder floors,
and declaration order. It does not assume any property of future actions. -/
theorem step_sound (v : s.Valid) (ok : step fuel s op arg = some t) :
    Progress s t (emitted op) := by
  unfold step at ok
  split at ok <;> try contradiction
  unfold dispatch at ok
  split at ok <;> try contradiction
  · split at ok <;> try contradiction
    cases ok
    exact v.push ⟨.sort, trivial, trivial⟩
  · split at ok <;> try contradiction
    obtain ⟨b, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have normal := v.binders.normal (List.mem_of_getElem? hit)
    refine v.push ⟨.var ?_, trivial, normal.shift _ _⟩
    simp [domains, hit]
  · obtain ⟨d, hit, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases eq
    have row := v.checked.mem (List.mem_of_getElem? hit)
    exact v.push ⟨.closed row.proof, row.witnessNormal, row.targetNormal⟩
  · exact bind_sound v ok
  · exact closePi_sound v ok
  · exact closeLam_sound v ok
  · exact apply_sound v ok
  · exact commit_sound v ok
  · exact commit_sound v ok

end FormLang.Stage2.TermKernel
