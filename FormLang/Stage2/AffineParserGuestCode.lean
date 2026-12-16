import FormLang.Stage2.NamedControlRun

/-!
# Resolved commands of `bootstrap/affine_source.form`

Each cursor is the actual suffix of the entry program, including labels.
The unlabelled cuts are proof boundaries, not additional guest commands.
`AffineParserGuestSource` checks the complete listing against the file.
-/
namespace FormLang.Stage2.AffineParserGuest
open NamedControl

abbrev St := NamedScalar.State 16
abbrev Cursor := List (Cmd 16)

namespace R
abbrev words : Fin 16 := 0
abbrev text : Fin 16 := 1
abbrev p : Fin 16 := 2
abbrev count : Fin 16 := 3
abbrev out : Fin 16 := 4
abbrev first : Fin 16 := 5
abbrev tok : Fin 16 := 6
abbrev start : Fin 16 := 7
abbrev ch : Fin 16 := 8
abbrev tail : Fin 16 := 9
abbrev stop : Fin 16 := 10
abbrev kind : Fin 16 := 11
abbrev val : Fin 16 := 12
abbrev twice : Fin 16 := 13
abbrev quad : Fin 16 := 14
abbrev terms : Fin 16 := 15
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "words", octets% "text", octets% "p", octets% "count",
   octets% "out", octets% "first", octets% "tok", octets% "start",
   octets% "ch", octets% "tail", octets% "stop", octets% "kind",
   octets% "val", octets% "twice", octets% "quad", octets% "terms"]

inductive Label where
  | measure | instruction | load | copy | scan | boundary
  | separator | advance | declaration | name | letter | term
  | number | digit | literal | accumulate | next_digit | emit
  | bad_register | publish | halt

def Label.bytes : Label → NamedParse.Bytes
  | .measure => octets% "measure"
  | .instruction => octets% "instruction"
  | .load => octets% "load"
  | .copy => octets% "copy"
  | .scan => octets% "scan"
  | .boundary => octets% "boundary"
  | .separator => octets% "separator"
  | .advance => octets% "advance"
  | .declaration => octets% "declaration"
  | .name => octets% "name"
  | .letter => octets% "letter"
  | .term => octets% "term"
  | .number => octets% "number"
  | .digit => octets% "digit"
  | .literal => octets% "literal"
  | .accumulate => octets% "accumulate"
  | .next_digit => octets% "next_digit"
  | .emit => octets% "emit"
  | .bad_register => octets% "bad_register"
  | .publish => octets% "publish"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def publish : Cursor :=
  .scalar (.store (.lit 2097152) (.reg R.count)) ::
  .scalar (.store (.lit 2097153) (.reg R.terms)) ::
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.bin (.reg R.out) .sub (.lit 2097152))) ::
  .label Label.halt.bytes :: halt

def bad_register : Cursor :=
  .scalar (.store (.lit 524286) (.lit 2)) ::
  .jump Label.halt.bytes ::
  .label Label.publish.bytes :: publish

def plus : Cursor :=
  .branch ⟨.load (.load (.reg R.tok)), .ne, .lit 43⟩ Label.halt.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 2))) ::
  .jump Label.term.bytes ::
  .label Label.bad_register.bytes :: bad_register

def more : Cursor :=
  .branch ⟨.reg R.tok, .eq, .reg R.tail⟩ Label.publish.bytes :: plus

def emit : Cursor :=
  .scalar (.store (.reg R.out) (.reg R.kind)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.reg R.val)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.terms (.bin (.reg R.terms) .add (.lit 1))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 2))) :: more

def destinationValue : Cursor :=
  .scalar (.store (.lit 2097154) (.reg R.val)) ::
  .scalar (.store (.lit 524286) (.lit 3)) ::
  .scalar (.assign R.terms (.lit 0)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 4))) ::
  .jump Label.term.bytes ::
  .label Label.emit.bytes :: emit

def digitsDone : Cursor :=
  .branch ⟨.reg R.kind, .eq, .lit 0⟩ Label.emit.bytes ::
  .branch ⟨.reg R.stop, .gt, .bin (.reg R.start) .add (.lit 2)⟩ Label.bad_register.bytes ::
  .branch ⟨.reg R.val, .gt, .lit 26⟩ Label.bad_register.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 1⟩ Label.emit.bytes :: destinationValue

def next_digit : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.stop⟩ Label.digit.bytes :: digitsDone

def accumulate : Cursor :=
  .scalar (.assign R.twice (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.quad (.bin (.reg R.twice) .add (.reg R.twice))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .sub (.lit 48))) ::
  .scalar (.assign R.val (.bin (.bin (.bin (.reg R.quad) .add (.reg R.quad)) .add (.reg R.twice)) .add (.reg R.ch))) ::
  .label Label.next_digit.bytes :: next_digit

def literal : Cursor :=
  .branch ⟨.reg R.p, .ge, .bin (.reg R.start) .add (.lit 20)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.val, .lt, .lit 1844674407370955161⟩ Label.accumulate.bytes ::
  .branch ⟨.reg R.val, .gt, .lit 1844674407370955161⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 53⟩ Label.halt.bytes ::
  .label Label.accumulate.bytes :: accumulate

def digit : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.halt.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 0⟩ Label.literal.bytes ::
  .branch ⟨.reg R.p, .ge, .bin (.reg R.start) .add (.lit 2)⟩ Label.next_digit.bytes ::
  .jump Label.accumulate.bytes ::
  .label Label.literal.bytes :: literal

def number : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.val (.lit 0)) ::
  .label Label.digit.bytes :: digit

def inputDigits : Cursor :=
  .scalar (.assign R.kind (.lit 1)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 2))) ::
  .label Label.number.bytes :: number

def inputToken : Cursor :=
  .branch ⟨.reg R.stop, .lt, .bin (.reg R.p) .add (.lit 3)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 110⟩ Label.halt.bytes :: inputDigits

def atom : Cursor :=
  .scalar (.assign R.p (.load (.reg R.tok))) ::
  .scalar (.assign R.stop (.load (.bin (.reg R.tok) .add (.lit 1)))) ::
  .scalar (.assign R.kind (.lit 0)) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 105⟩ Label.number.bytes :: inputToken

def term : Cursor :=
  .branch ⟨.reg R.tok, .ge, .reg R.tail⟩ Label.halt.bytes :: atom

def outDigits : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.kind (.lit 2)) ::
  .jump Label.number.bytes ::
  .label Label.term.bytes :: term

def outToken : Cursor :=
  .branch ⟨.reg R.stop, .lt, .bin (.reg R.p) .add (.lit 4)⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 111⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 117⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .ne, .lit 116⟩ Label.halt.bytes :: outDigits

def destination : Cursor :=
  .scalar (.assign R.tok (.bin (.reg R.first) .add (.lit 6))) ::
  .scalar (.assign R.p (.load (.reg R.tok))) ::
  .scalar (.assign R.stop (.load (.bin (.reg R.tok) .add (.lit 1)))) :: outToken

def punctuation : Cursor :=
  .branch ⟨.load (.load (.bin (.reg R.first) .add (.lit 4))), .ne, .lit 58⟩ Label.halt.bytes ::
  .branch ⟨.load (.load (.bin (.reg R.first) .add (.lit 8))), .ne, .lit 61⟩ Label.halt.bytes :: destination

def letter : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .load (.bin (.reg R.first) .add (.lit 3))⟩ Label.name.bytes :: punctuation

def name : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.halt.bytes ::
  .label Label.letter.bytes :: letter

def nameStart : Cursor :=
  .scalar (.assign R.p (.load (.bin (.reg R.first) .add (.lit 2)))) ::
  .label Label.name.bytes :: name

def affineToken : Cursor :=
  .branch ⟨.load (.bin (.reg R.tail) .add (.lit 3)), .ne, .bin (.reg R.p) .add (.lit 6)⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 97⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 102⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .ne, .lit 102⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .lit 105⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 4)), .ne, .lit 110⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 5)), .ne, .lit 101⟩ Label.halt.bytes :: nameStart

def affineStart : Cursor :=
  .scalar (.assign R.p (.load (.bin (.reg R.tail) .add (.lit 2)))) :: affineToken

def byToken : Cursor :=
  .branch ⟨.load (.bin (.reg R.tail) .add (.lit 1)), .ne, .bin (.reg R.p) .add (.lit 2)⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 98⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 121⟩ Label.halt.bytes :: affineStart

def ending : Cursor :=
  .scalar (.assign R.tail (.bin (.reg R.tok) .sub (.lit 4))) ::
  .scalar (.assign R.p (.load (.reg R.tail))) :: byToken

def theoremToken : Cursor :=
  .branch ⟨.load (.bin (.reg R.first) .add (.lit 1)), .ne, .bin (.reg R.text) .add (.lit 7)⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.text), .ne, .lit 116⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 1)), .ne, .lit 104⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 2)), .ne, .lit 101⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 3)), .ne, .lit 111⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 4)), .ne, .lit 114⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 5)), .ne, .lit 101⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.text) .add (.lit 6)), .ne, .lit 109⟩ Label.halt.bytes :: ending

def trim : Cursor :=
  .branch ⟨.load (.reg R.first), .ne, .reg R.text⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .sub (.lit 1)), .ne, .reg R.p⟩ Label.halt.bytes :: theoremToken

def declaration : Cursor :=
  .branch ⟨.reg R.tok, .lt, .bin (.reg R.first) .add (.lit 16)⟩ Label.halt.bytes :: trim

def advance : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.start (.reg R.p)) ::
  .jump Label.scan.bytes ::
  .label Label.declaration.bytes :: declaration

def separator : Cursor :=
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.declaration.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 32⟩ Label.advance.bytes ::
  .scalar (.store (.reg R.tok) (.reg R.p)) ::
  .scalar (.store (.bin (.reg R.tok) .add (.lit 1)) (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 2))) ::
  .label Label.advance.bytes :: advance

def boundary : Cursor :=
  .branch ⟨.reg R.start, .eq, .reg R.p⟩ Label.separator.bytes ::
  .scalar (.store (.reg R.tok) (.reg R.start)) ::
  .scalar (.store (.bin (.reg R.tok) .add (.lit 1)) (.reg R.p)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 2))) ::
  .label Label.separator.bytes :: separator

def classify : Cursor :=
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 9⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 11⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 12⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 58⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 61⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 43⟩ Label.boundary.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan.bytes ::
  .label Label.boundary.bytes :: boundary

def scan : Cursor :=
  .branch ⟨.reg R.p, .gt, .bin (.reg R.text) .add (.lit 131072)⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) :: classify

def copied : Cursor :=
  .scalar (.store (.lit 524286) (.lit 1)) ::
  .scalar (.assign R.first (.lit 1200000)) ::
  .scalar (.assign R.tok (.reg R.first)) ::
  .scalar (.assign R.start (.reg R.p)) ::
  .label Label.scan.bytes :: scan

def copy : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.load (.bin (.reg R.p) .add (.lit 2)))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.load (.bin (.reg R.p) .add (.lit 3)))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 4))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .branch ⟨.reg R.p, .lt, .reg R.text⟩ Label.instruction.bytes :: copied

def load : Cursor :=
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
  .label Label.copy.bytes :: copy

def instruction : Cursor :=
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.load.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .gt, .lit 26⟩ Label.halt.bytes ::
  .jump Label.copy.bytes ::
  .label Label.load.bytes :: load

def aligned : Cursor :=
  .scalar (.store (.lit 524286) (.lit 4)) ::
  .scalar (.assign R.p (.lit 524289)) ::
  .scalar (.assign R.out (.lit 2097155)) ::
  .label Label.instruction.bytes :: instruction

def measured : Cursor :=
  .branch ⟨.reg R.p, .ne, .reg R.text⟩ Label.halt.bytes :: aligned

def measure : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .scalar (.assign R.count (.bin (.reg R.count) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.text⟩ Label.measure.bytes :: measured

def entry : Cursor :=
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.store (.lit 524286) (.lit 5)) ::
  .scalar (.assign R.words (.load (.lit 524288))) ::
  .branch ⟨.reg R.words, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.words, .gt, .lit 524288⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 524289)) ::
  .scalar (.assign R.text (.bin (.reg R.p) .add (.reg R.words))) ::
  .scalar (.assign R.count (.lit 0)) ::
  .label Label.measure.bytes :: measure

end B

def Label.cursor : Label → Cursor
  | .measure => B.measure
  | .instruction => B.instruction
  | .load => B.load
  | .copy => B.copy
  | .scan => B.scan
  | .boundary => B.boundary
  | .separator => B.separator
  | .advance => B.advance
  | .declaration => B.declaration
  | .name => B.name
  | .letter => B.letter
  | .term => B.term
  | .number => B.number
  | .digit => B.digit
  | .literal => B.literal
  | .accumulate => B.accumulate
  | .next_digit => B.next_digit
  | .emit => B.emit
  | .bad_register => B.bad_register
  | .publish => B.publish
  | .halt => B.halt

def Label.index : Label → Nat
  | .measure => 8
  | .instruction => 16
  | .load => 23
  | .copy => 25
  | .scan => 37
  | .boundary => 50
  | .separator => 55
  | .advance => 61
  | .declaration => 65
  | .name => 91
  | .letter => 100
  | .term => 115
  | .number => 125
  | .digit => 128
  | .literal => 135
  | .accumulate => 140
  | .next_digit => 145
  | .emit => 157
  | .bad_register => 167
  | .publish => 170
  | .halt => 175

/-- Jump witnesses locate their actual definition in the one entry list. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.AffineParserGuest
