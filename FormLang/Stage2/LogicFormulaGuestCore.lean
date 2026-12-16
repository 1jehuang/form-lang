import FormLang.Stage2.LogicRadixGuestRows
import FormLang.Stage2.LogicSourceGuards
import FormLang.Stage2.LogicTacticGuestTape

/-!
# Slot 12: stack and node interfaces of the formula reader

All cursors below are cursors of the resolved guest. In particular, the
lookahead may include a lexer's unused punctuation or malformed numeral.
The reader, not the lexer, has to show that every consumed word is good.
-/
namespace FormLang.Stage2.LogicParserGuest
open LogicSource (Bytes Token punctuation ident)

private def symbol (v : Nat) := if v = 45 then some Token.arrow else punctuation v

private theorem symbol_range {v t} (mk : symbol v = some t) : 0 < v ∧ v < 128 := by
  unfold symbol at mk
  split at mk
  · subst v; decide
  unfold punctuation at mk
  split at mk <;> first | contradiction | decide

private theorem raw_mark {m addr x v t} (d : Dictionary m addr) (valid : Raw.Valid addr x)
    (mk : symbol v = some t) (eq : x.word addr = v) : x = .good t := by
  subst v
  have low := (symbol_range mk).2
  cases x with
  | bad n =>
    change symbol n = _ at mk
    rw [symbol, ite_eq_right valid.2.2.1, valid.2.2.2] at mk
    contradiction
  | good tok =>
    cases tok with
    | name w =>
      change addr w < 128 at low
      have := (d.bounds (w := w) valid).1
      omega
    | number n => change n + 128 < 128 at low; omega
    | _ => exact congrArg Raw.good (Option.some.inj mk)

/-- Invert an actual punctuation comparison, including the special arrow
word. No malformed word can discharge one of these guards. -/
theorem Tactics.Tape.mark {m initial addr i stop xs} (h : Tactics.Tape m addr i stop xs)
    (d : Dictionary initial addr) {v t}
    (mk : (if v = 45 then some Token.arrow else punctuation v) = some t) (eq : m i = v) :
    ∃ rest, xs = .good t :: rest := by
  cases xs with
  | nil => exact False.elim ((Nat.ne_of_gt (symbol_range mk).1) (eq.symm.trans h.zero))
  | cons x xs =>
    have e := raw_mark d (h.valid _ (.head _)) mk (h.head.symm.trans eq)
    exact ⟨xs, by rw [e]⟩

namespace Climb
open Radix Tactics

/-- A present row, not just an equation with the absent sentinel. -/
structure Hit (f : Table) (tag a b p : Nat) : Prop where
  found : f a (8*b + tag) = p
  live : p ≠ 0

section
variable {addr : Names} {s : St} {f g : Table} {tag a b p : Nat}

theorem Hit.grow (row : Hit f tag a b p) (ext : Extends f g) : Hit g tag a b p :=
  ⟨(ext (row.found.symm ▸ row.live)).trans row.found, row.live⟩

theorem Hit.root (row : Hit f tag a b p) (inv : Inv addr s f) : Root addr s p :=
  row.found ▸ inv.root (row.found.symm ▸ row.live)

theorem Hit.bound (row : Hit f tag a b p) (inv : Inv addr s f) : p < 1943216 :=
  row.found ▸ inv.bound _ _

theorem Hit.public (row : Hit f tag a b p) (inv : Inv addr s f) (small : tag < 5) :
    Public s p := row.found ▸ inv.public (row.found.symm ▸ row.live) small

theorem Hit.privateRow (row : Hit f 5 a b p) (inv : Inv addr s f) : Private s p :=
  row.found ▸ inv.privateRow (row.found.symm ▸ row.live)

theorem Hit.physical (row : Hit f tag a b p) (inv : Inv addr s f) (small : tag < 8) :
    s.mem (p+524288) = tag ∧ s.mem (p+524289) = a ∧ s.mem (p+524290) = b :=
  ((inv.physical_iff small).mp ⟨row.found,row.live⟩).2

end

/-- A concrete witness for the private `(5, name, suffix)` records. -/
inductive Key (addr : Names) (f : Table) : List Bytes → Nat → Prop where
  | nil : Key addr f [] 0
  | cons {w ws q p} : addr w ≠ 0 → Key addr f ws q → Hit f 5 (addr w) q p →
      Key addr f (w :: ws) p

inductive Base (addr : Names) (f : Table) : List Bytes → Nat → Prop where
  | unit {a p} : Hit f 0 1 0 a → Hit f 1 a a p → Base addr f [] p
  | list {w ws q p} : Key addr f (w :: ws) q → Hit f 0 q 0 p → Base addr f (w :: ws) p

/-- A ledger is expanded exactly at its leading induction variable. Even
in the cons pass the ledger atom denotes the *whole* original key. -/
inductive LedgerValue (addr : Names) (f : Table) (mode v : Nat) : List Bytes → Nat → Prop where
  | empty {p} : Base addr f [] p → LedgerValue addr f mode v [] p
  | keep {w ws p} : (mode ≠ 1 ∨ addr w ≠ v) → (mode ≠ 2 ∨ addr w ≠ v) →
      Base addr f (w :: ws) p → LedgerValue addr f mode v (w :: ws) p
  | drop {w ws p} : mode = 1 → addr w = v → Base addr f ws p →
      LedgerValue addr f mode v (w :: ws) p
  | prepend {w ws a q p} : mode = 2 → addr w = v → Hit f 0 2 0 a →
      Base addr f (w :: ws) q → Hit f 2 a q p → LedgerValue addr f mode v (w :: ws) p

variable {addr : Names} {p : Nat} {f g : Table} {ws : List Bytes} {mode v : Nat}

theorem Key.grow (key : Key addr f ws p) (ext : Extends f g) : Key addr g ws p := by
  induction key with
  | nil => exact .nil
  | cons live _ row ih => exact .cons live ih (row.grow ext)

theorem Base.grow (base : Base addr f ws p) (ext : Extends f g) : Base addr g ws p := by
  cases base with
  | unit unit imp => exact .unit (unit.grow ext) (imp.grow ext)
  | list key atom => exact .list (key.grow ext) (atom.grow ext)

theorem LedgerValue.grow (val : LedgerValue addr f mode v ws p) (ext : Extends f g) :
    LedgerValue addr g mode v ws p := by
  cases val with
  | empty base => exact .empty (base.grow ext)
  | keep nil cons base => exact .keep nil cons (base.grow ext)
  | drop nil eq base => exact .drop nil eq (base.grow ext)
  | prepend cons eq head base conj =>
    exact .prepend cons eq (head.grow ext) (base.grow ext) (conj.grow ext)

/-- The directive is either absent, or names a live full spelling. -/
def Directive (addr : Names) (s : St) : Option Bytes → Prop
  | none => s.regs R.variableId = 0
  | some w => addr w ≠ 0 ∧ s.regs R.variableId = addr w

/-- Persistent caller data. The stack and found bit have their own, more
local, invariants. Slots 5005 and 5006 are written only *between* passes. -/
structure Frame (s t : St) (f g : Table) : Prop where
  grow : Extends f g
  mode : t.regs R.mode = s.regs R.mode
  variableId : t.regs R.variableId = s.regs R.variableId
  indices : t.regs R.indices = s.regs R.indices
  first : t.mem 5002 = s.mem 5002
  orig : t.mem 5005 = s.mem 5005
  nil : t.mem 5006 = s.mem 5006
  script : ∀ i, 1048576 ≤ i → i < s.mem 5002 + 524288 → t.mem i = s.mem i
  tokens : ∀ i, 2600000 ≤ i → i < 3000000 → t.mem i = s.mem i

/-- A full invocation of the ledger scanner never touches the parser stack. -/
structure LedgerReturn (addr : Names) (s t : St) (f g : Table) (pick : Option Bytes)
    (xs ys : List Raw) (ws : List Bytes) : Prop extends Frame s t f g where
  stack : t.regs R.stack = s.regs R.stack
  binder : t.regs R.binder = s.regs R.binder
  saved : ∀ i, 6000 ≤ i → i ≤ 6259 → t.mem i = s.mem i
  parse : ∀ rest : LogicSource.Tokens, ys = rest.map Raw.good →
    ∃ ts, xs = ts.map Raw.good ∧ LogicSource.Path ts ws rest
  live : ∀ w ∈ ws, addr w ≠ 0
  guard : ∀ w, pick = some w → ident w ∉ (ws.map ident).tail ∧
    (t.mem 5004 ≠ 0 ↔ s.mem 5004 ≠ 0 ∨ ident w ∈ ws.map ident)
  value : LedgerValue addr g (s.regs R.mode) (s.regs R.variableId) ws (t.regs R.node)
  binders : ∀ a b, g a (8*b + 3) = f a (8*b + 3)

/-- Dictionary facts about the original lexer state and about the words
which remain unchanged after eigenvariable assignment are kept separate. -/
structure Ready (addr : Names) (s : St) (f : Table) : Prop where
  inv : Inv addr s f
  key : ∀ {w}, addr w ≠ 0 → s.mem (addr w + 3) = LogicSource.keywordKey w

/-- The only callee of the formula loop outside its own control tree is
`intern`. Its low-level contract mentions no source syntax. -/
structure Context (addr : Names) where
  initial : RAM
  dict : Dictionary initial addr
  intern : TotalCut addr

/-- The cut begins after recognizing `Holds`, *before* advancing over the
opening bracket. No prefix syntax, whole-stream validity, or successful
publication is a precondition. -/
def LedgerCut {addr : Names} (_C : Context addr) : Prop :=
  ∀ {s : St} {f : Table} {pick : Option Bytes} {stop : Nat} {xs : List Raw},
    Ready addr s f → Directive addr s pick →
    Tape s.mem addr (s.regs R.tok) stop (.good .openList :: xs) → ¬Rejected B.holds s →
    ∃ t g ws ys, Run B.holds s B.suffix t ∧ Ready addr t g ∧
      Tape t.mem addr (t.regs R.tok) stop ys ∧ LedgerReturn addr s t f g pick xs ys ws

end Climb
end FormLang.Stage2.LogicParserGuest
