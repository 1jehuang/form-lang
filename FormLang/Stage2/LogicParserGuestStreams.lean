import FormLang.Stage2.LogicParserGuestRun
import FormLang.Stage2.LogicSourceWords
import FormLang.Stage1.Run

/-! The physical lexer-to-parser boundary of `logic_source.form`. The raw
stream really can contain unused punctuation and the guest's 127 token.
Neither can be mistaken for a number, a name, a terminator or a grammar
symbol. The parser consumers, not the lexer, have to rule those out. -/
namespace FormLang.Stage2.LogicParserGuest
open SelfHost
open LogicSource (Bytes Token Identifier keywordKey Keyword punctuation)

/-- The end marker is written and `tok` has been reset to the script.
Nothing from either stream has been consumed yet. -/
def B.streams : Cursor := B.end_text.drop 2

inductive Raw where
  | good (t : Token)
  | bad (v : Nat)
  deriving DecidableEq, Repr

def Raw.word (addr : Bytes → Nat) : Raw → Nat
  | .good (.name w) => addr w
  | .good (.number n) => n + 128
  | .good .left => 40
  | .good .right => 41
  | .good .openList => 91
  | .good .closeList => 93
  | .good .comma => 44
  | .good .dot => 46
  | .good .semi => 59
  | .good .amp => 38
  | .good .arrow => 45
  | .bad v => v

def Raw.Valid (addr : Bytes → Nat) : Raw → Prop
  | .good (.name w) => addr w ≠ 0
  | .good (.number n) => n < 100000
  | .good _ => True
  | .bad v => 0 < v ∧ v < 128 ∧ v ≠ 45 ∧ punctuation v = none

/-- Only spellings that have actually been emitted need to be in the
public dictionary. Internal prefixes may have no initialized key yet. -/
structure Dictionary (m : Nat → Nat) (addr : Bytes → Nat) : Prop where
  id : ∀ {w}, addr w ≠ 0 → Identifier w
  bounds : ∀ {w}, addr w ≠ 0 → 3000000 ≤ addr w ∧ addr w + 5 ≤ 4310720
  aligned : ∀ {w}, addr w ≠ 0 → addr w % 5 = 0
  inj : ∀ {v w}, addr v ≠ 0 → addr w ≠ 0 → (addr v = addr w ↔ v = w)
  key : ∀ {w}, addr w ≠ 0 → m (addr w + 3) = keywordKey w
  index : ∀ {w}, addr w ≠ 0 → m (addr w + 4) = 0
  root : ∀ {w}, addr w ≠ 0 → m (5000000 + addr w) = 0

variable {m addr : Nat → Nat} {a : Bytes → Nat} {v w k : Bytes} {n : Nat}

theorem Dictionary.keyword (d : Dictionary m a) (live : a w ≠ 0) (kw : Keyword k n) :
    m (a w + 3) = n ↔ w = k := by
  rw [d.key live, LogicSource.keywordKey_iff (d.id live) kw]

theorem Dictionary.apart (d : Dictionary m a) (x : a v ≠ 0) (y : a w ≠ 0) (ne : v ≠ w) :
    a v + 5 ≤ a w ∨ a w + 5 ≤ a v := by
  have := d.aligned x
  have := d.aligned y
  have := mt (d.inj x y).mp ne
  omega

structure Streams (s : St) (addr : Bytes → Nat) (gs ts : List Raw) : Prop where
  dict : Dictionary s.mem addr
  goal : At s.mem 2600000 (gs.map (Raw.word addr) ++ [0])
  script : At s.mem (2600000 + gs.length + 1) (ts.map (Raw.word addr) ++ [0])
  tok : s.regs R.tok = 2600000 + gs.length + 1
  status : s.mem 524286 = 1 ∧ s.mem 524287 = 0
  length : gs.length + 1 + ts.length ≤ 262144
  valid : ∀ x ∈ gs ++ ts, x.Valid addr

end FormLang.Stage2.LogicParserGuest
