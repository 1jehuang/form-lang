import FormLang.Stage2.LogicFormulaGuestRoute
import FormLang.Stage2.LogicFormulaGuestValue

/-!
# Invariants at a recursive call of the resolved precedence climber

A depth of zero is a possible *entry*, at stack 6258, but cannot pass the
first guard. A return preserves the caller's tag and its left child. The
syntax invariant runs backwards from an arbitrary good suffix: in
particular it imposes no well-formedness requirement on the entry tape.
-/
namespace FormLang.Stage2.LogicParserGuest.Climb
open Radix Tactics
open LogicSource (Scope Term Bytes Tokens Token Formula Prec ident paths)

structure Pass where
  stop : Nat
  pick : Option Bytes
  mode : Nat
  v : Nat

def Binding (addr : Names) (s : St) : Scope → Prop
  | .outer => s.regs R.binder = 0
  | .bound i => addr i ≠ 0 ∧ s.regs R.binder = addr i

structure Input (addr : Names) (d : Pass) (sc : Scope) (xs : List Raw) (s : St) (f : Table) : Prop where
  ready : Ready addr s f
  binders : Binders addr d.v f
  directive : Directive addr s d.pick
  mode : s.regs R.mode = d.mode
  variableId : s.regs R.variableId = d.v
  binding : Binding addr s sc
  tape : Tape s.mem addr (s.regs R.tok) d.stop xs

structure Level (n : Nat) (s : St) : Prop where
  lo : 6000 ≤ sp s
  depth : sp s + 2*n = 6258

/-- The saved range includes both words of the current frame. -/
structure Stay (s t : St) (f g : Table) : Prop extends Frame s t f g where
  stack : sp t = sp s
  binder : t.regs R.binder = s.regs R.binder
  saved : ∀ i, 6000 ≤ i → i ≤ sp s + 1 → i ≤ 6259 → t.mem i = s.mem i

/-- `paths` under a binder is just `paths` of its enclosing universal. -/
def ledgers : (sc : Scope) → Term sc → List (List Nat)
  | .outer, x => paths x
  | .bound _, x => paths (.extra x)

def Guard (d : Pass) (s t : St) (ps : List (List Nat)) : Prop :=
  ∀ w, d.pick = some w → (∀ ys ∈ ps, ident w ∉ ys.tail) ∧
    (t.mem 5004 ≠ 0 ↔ s.mem 5004 ≠ 0 ∨ ∃ ys ∈ ps, ident w ∈ ys)

/-- Inversion of a consumed portion, including negative lookaheads. Only
at the root is the unconsumed suffix known to be empty. -/
def Decodes (n : Nat) (sc : Scope) (p : Prec) (xs : List Raw) (x : Term sc) (ys : List Raw) :=
  ∀ rest : Tokens, ys = rest.map Raw.good → ∃ ts, xs = ts.map Raw.good ∧ Formula n sc p ts x rest

structure Parsed (addr : Names) (d : Pass) (n : Nat) (sc : Scope) (p : Prec)
    (xs : List Raw) (x : Term sc) (ys : List Raw) (s t : St) (f g : Table) : Prop extends Stay s t f g where
  out : Input addr d sc ys t g
  guard : Guard d s t (ledgers sc x)
  value : Value addr g d.mode d.v sc x (t.regs R.node)
  parse : Decodes n sc p xs x ys

def priority (tag : Nat) := if tag = 2 then Prec.tight else Prec.loose

def Stopped (tag : Nat) (s : St) := word s ≠ 38 ∧ (word s ≠ 45 ∨ tag = 2)

/-- Induction predicate on the remaining depth. The callee leaves the
caller frame intact at `returned`, even when that frame has tag 0. -/
def Climber (addr : Names) (n : Nat) : Prop :=
  ∀ {d sc xs s f}, Input addr d sc xs s f → Level n s → ¬Rejected B.formula s →
    ∃ t g x ys, Run B.formula s B.returned t ∧
      Parsed addr d n sc (priority (top s)) xs x ys s t f g ∧ Stopped (top s) t

variable {addr : Names} {d : Pass} {sc sc' : Scope} {xs ys : List Raw}
  {s t u : St} {n k : Nat} {f g h : Table} {p : Prec} {x : Term sc}

theorem Level.hi (level : Level n s) : sp s ≤ 6258 := by have := level.depth; omega

theorem Level.room (level : Level (n+1) s) : sp s ≤ 6256 := by have := level.depth; omega

theorem Level.child (level : Level (n+1) s) (up : sp t = sp s + 2) : Level n t := by
  have := level.depth
  have := level.lo
  exact ⟨by omega,by omega⟩

theorem Level.same (level : Level n s) (stack : sp t = sp s) : Level n t :=
  ⟨by rw [stack]; exact level.lo, by rw [stack]; exact level.depth⟩

theorem Stay.top_eq (st : Stay s t f g) (l : Level n s) : top t = top s := by
  unfold top
  rw [st.stack]
  exact st.saved _ l.lo (by omega) (Nat.le_trans l.hi (by decide))

theorem Stay.trans (st : Stay s t f g) (tu : Stay t u g h) : Stay s u f h :=
  ⟨st.toFrame.trans tu.toFrame,tu.stack.trans st.stack,tu.binder.trans st.binder,
    fun i lo hi bound => (tu.saved i lo (by rwa [st.stack]) bound).trans (st.saved i lo hi bound)⟩

theorem Stay.same (mode : t.regs R.mode = s.regs R.mode)
    (var : t.regs R.variableId = s.regs R.variableId) (idx : t.regs R.indices = s.regs R.indices)
    (mem : t.mem = s.mem) (stack : sp t = sp s) (binder : t.regs R.binder = s.regs R.binder) :
    Stay s t f f :=
  ⟨.same mode var idx mem,stack,binder,fun i _ _ _ => congrFun mem i⟩

theorem Stay.returned (ready : Ready addr s f) (ret : Returns s t f g) : Stay s t f g :=
  ⟨returned_frame ready ret,ret.regs R.stack (by decide),ret.regs _ (by decide),
    fun i lo _ hi => returned_saved ret i (by omega) hi⟩

theorem Guard.empty (same : t.mem 5004 = s.mem 5004) : Guard d s t [] := by
  intro w _
  simp [same]

theorem Guard.move {ps} (guard : Guard d s t ps) {s' t' : St}
    (before : s'.mem 5004 = s.mem 5004) (after : t'.mem 5004 = t.mem 5004) :
    Guard d s' t' ps := by unfold Guard; rw [before,after]; exact guard

theorem Guard.append {ps qs} (left : Guard d s t ps) (right : Guard d t u qs) :
    Guard d s u (ps ++ qs) := by
  intro w pick
  obtain ⟨al,hl⟩ := left w pick
  obtain ⟨ar,hr⟩ := right w pick
  refine ⟨fun ys mem => (List.mem_append.mp mem).elim (al ys) (ar ys),?_⟩
  rw [hr,hl,or_assoc]
  apply or_congr_right
  constructor
  · rintro (⟨ys,h,x⟩ | ⟨ys,h,x⟩)
    · exact ⟨ys,List.mem_append_left _ h,x⟩
    · exact ⟨ys,List.mem_append_right _ h,x⟩
  · rintro ⟨ys,mem,x⟩
    exact (List.mem_append.mp mem).imp (fun h => ⟨ys,h,x⟩) (fun h => ⟨ys,h,x⟩)

theorem Input.pending (m : Input addr d sc xs s f) : Pending s := m.ready.inv.pending

theorem Input.move (m : Input addr d sc xs s f) (ready : Ready addr t g) (fr : Frame s t f g)
    (bs : Binders addr d.v g) (binding : Binding addr t sc')
    (tape : Tape s.mem addr (t.regs R.tok) d.stop ys) : Input addr d sc' ys t g :=
  ⟨ready,bs,fr.directive m.directive,fr.mode.trans m.mode,fr.variableId.trans m.variableId,
    binding,tape.frame fr.tokens⟩

theorem Input.regs (m : Input addr d sc xs s f) (n : t.regs R.n = s.regs R.n)
    (idx : t.regs R.indices = s.regs R.indices) (out : t.regs R.out = s.regs R.out)
    (heap : t.regs R.heap = s.regs R.heap) (mode : t.regs R.mode = s.regs R.mode)
    (var : t.regs R.variableId = s.regs R.variableId) (mem : t.mem = s.mem)
    (binding : Binding addr t sc') (tape : Tape s.mem addr (t.regs R.tok) d.stop ys) :
    Input addr d sc' ys t f :=
  m.move (m.ready.frame n idx out heap fun i _ => congrFun mem i) (.same mode var idx mem)
    m.binders binding tape

theorem Binding.same (binding : Binding addr s sc) (eq : t.regs R.binder = s.regs R.binder) :
    Binding addr t sc := by cases sc <;> simp only [Binding,eq] <;> exact binding

theorem Input.returned (m : Input addr d sc xs s f) (ready : Ready addr t g)
    (ret : Returns s t f g) (bs : Binders addr d.v g) : Input addr d sc xs t g :=
  m.move ready (returned_frame m.ready ret) bs (m.binding.same (ret.regs _ (by decide)))
    (by rw [ret.regs R.tok (by decide)]; exact m.tape)

theorem returned_word (ret : Returns s t f g) (m : Input addr d sc xs s f) : word t = word s := by
  have hi := m.tape.hi
  have endAt := m.tape.endAt
  unfold word
  rw [ret.regs R.tok (by decide)]
  exact (returned_frame m.ready ret).tokens _ m.tape.lo (by omega)

theorem not_head {tok : Token} {stop : Nat} (tape : Tape s.mem addr (s.regs R.tok) stop xs)
    {ts : Tokens} (good : xs = ts.map Raw.good) (ne : word s ≠ Raw.word addr (.good tok)) :
    ts.head? ≠ some tok := by
  rintro eq
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp eq
  subst xs
  exact ne (Tactics.Tape.head (xs := rest.map Raw.good) tape)

end FormLang.Stage2.LogicParserGuest.Climb
