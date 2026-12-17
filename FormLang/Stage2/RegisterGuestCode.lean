import FormLang.Stage2.NamedControlRun

/-! Resolved slot 8 commands of `bootstrap/registers.form`. Each block
is a continuation of the same program, not an independent routine.
`RegisterGuestSource` checks every command against the shipped file. -/
namespace FormLang.Stage2.RegisterGuest
open NamedControl

abbrev St := NamedScalar.State 23
abbrev Cursor := List (Cmd 23)
abbrev Code := Cursor

namespace R
abbrev p : Fin 23 := 0
abbrev cursor : Fin 23 := 1
abbrev heap : Fin 23 := 2
abbrev gap : Fin 23 := 3
abbrev ch : Fin 23 := 4
abbrev link : Fin 23 := 5
abbrev name : Fin 23 := 6
abbrev start : Fin 23 := 7
abbrev val : Fin 23 := 8
abbrev twice : Fin 23 := 9
abbrev quad : Fin 23 := 10
abbrev count : Fin 23 := 11
abbrev pc : Fin 23 := 12
abbrev tmp : Fin 23 := 13
abbrev target : Fin 23 := 14
abbrev mode : Fin 23 := 15
abbrev cmp : Fin 23 := 16
abbrev sp : Fin 23 := 17
abbrev left : Fin 23 := 18
abbrev op : Fin 23 := 19
abbrev item : Fin 23 := 20
abbrev dst : Fin 23 := 21
abbrev field : Fin 23 := 22
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "p", octets% "cursor", octets% "heap", octets% "gap",
   octets% "ch", octets% "link", octets% "name", octets% "start",
   octets% "val", octets% "twice", octets% "quad", octets% "count",
   octets% "pc", octets% "tmp", octets% "target", octets% "mode",
   octets% "cmp", octets% "sp", octets% "left", octets% "op",
   octets% "item", octets% "dst", octets% "field"]

inductive Label where
  | span | keywords | scan | classify | letter
  | sibling | allocate | matched | delimiter | punctuation
  | whitespace | «skip» | comment | line_feed | symbol
  | numeral | digit | accumulate | literal | token
  | end_text | parse | terminated | register_list | program
  | vector_list | vector_init | scalar_only | next_line | «label»
  | store_address | condition | assignment | expression | begin_expr
  | atom | «open» | «constant» | combine | «first»
  | write_value | write_slot | operator | result | address
  | scalar_store | store | vector_assignment | shift | vector_rhs
  | complement | scalar_value | broadcast | single | vector_address
  | vector_load | vector_store | transfer | checked | memory_op
  | reserve | slot | comparison | order | equals
  | right | test | swap | subtract | equality
  | branch | jump | finish | index | powers
  | power | header | row | backward | opcode
  | space | separate | highest | decimal | quotient
  | write | advance | publish | halt

def Label.bytes : Label → NamedParse.Bytes
  | .span => octets% "span"
  | .keywords => octets% "keywords"
  | .scan => octets% "scan"
  | .classify => octets% "classify"
  | .letter => octets% "letter"
  | .sibling => octets% "sibling"
  | .allocate => octets% "allocate"
  | .matched => octets% "matched"
  | .delimiter => octets% "delimiter"
  | .punctuation => octets% "punctuation"
  | .whitespace => octets% "whitespace"
  | .skip => octets% "skip"
  | .comment => octets% "comment"
  | .line_feed => octets% "line_feed"
  | .symbol => octets% "symbol"
  | .numeral => octets% "numeral"
  | .digit => octets% "digit"
  | .accumulate => octets% "accumulate"
  | .literal => octets% "literal"
  | .token => octets% "token"
  | .end_text => octets% "end_text"
  | .parse => octets% "parse"
  | .terminated => octets% "terminated"
  | .register_list => octets% "register_list"
  | .program => octets% "program"
  | .vector_list => octets% "vector_list"
  | .vector_init => octets% "vector_init"
  | .scalar_only => octets% "scalar_only"
  | .next_line => octets% "next_line"
  | .label => octets% "label"
  | .store_address => octets% "store_address"
  | .condition => octets% "condition"
  | .assignment => octets% "assignment"
  | .expression => octets% "expression"
  | .begin_expr => octets% "begin_expr"
  | .atom => octets% "atom"
  | .open => octets% "open"
  | .constant => octets% "constant"
  | .combine => octets% "combine"
  | .first => octets% "first"
  | .write_value => octets% "write_value"
  | .write_slot => octets% "write_slot"
  | .operator => octets% "operator"
  | .result => octets% "result"
  | .address => octets% "address"
  | .scalar_store => octets% "scalar_store"
  | .store => octets% "store"
  | .vector_assignment => octets% "vector_assignment"
  | .shift => octets% "shift"
  | .vector_rhs => octets% "vector_rhs"
  | .complement => octets% "complement"
  | .scalar_value => octets% "scalar_value"
  | .broadcast => octets% "broadcast"
  | .single => octets% "single"
  | .vector_address => octets% "vector_address"
  | .vector_load => octets% "vector_load"
  | .vector_store => octets% "vector_store"
  | .transfer => octets% "transfer"
  | .checked => octets% "checked"
  | .memory_op => octets% "memory_op"
  | .reserve => octets% "reserve"
  | .slot => octets% "slot"
  | .comparison => octets% "comparison"
  | .order => octets% "order"
  | .equals => octets% "equals"
  | .right => octets% "right"
  | .test => octets% "test"
  | .swap => octets% "swap"
  | .subtract => octets% "subtract"
  | .equality => octets% "equality"
  | .branch => octets% "branch"
  | .jump => octets% "jump"
  | .finish => octets% "finish"
  | .index => octets% "index"
  | .powers => octets% "powers"
  | .power => octets% "power"
  | .header => octets% "header"
  | .row => octets% "row"
  | .backward => octets% "backward"
  | .opcode => octets% "opcode"
  | .space => octets% "space"
  | .separate => octets% "separate"
  | .highest => octets% "highest"
  | .decimal => octets% "decimal"
  | .quotient => octets% "quotient"
  | .write => octets% "write"
  | .advance => octets% "advance"
  | .publish => octets% "publish"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def publish : Cursor :=
  .scalar (.store (.lit 524287) (.bin (.reg R.cursor) .sub (.lit 1048576))) ::
  .label Label.halt.bytes ::
  halt

def advance : Cursor :=
  .scalar (.assign R.p (.reg R.field)) ::
  .jump Label.row.bytes ::
  .label Label.publish.bytes ::
  publish

def next_field : Cursor :=
  .scalar (.assign R.field (.bin (.reg R.field) .add (.lit 1))) ::
  .branch ⟨.reg R.field, .eq, .reg R.p⟩ Label.row.bytes ::
  .branch ⟨.reg R.field, .eq, .bin (.reg R.p) .add (.lit 4)⟩ Label.advance.bytes ::
  .scalar (.assign R.val (.load (.reg R.field))) ::
  .jump Label.space.bytes ::
  .label Label.advance.bytes ::
  advance

def write : Cursor :=
  .branch ⟨.reg R.cursor, .ge, .reg R.start⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.cursor) (.reg R.ch)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 1))) ::
  .scalar (.assign R.link (.bin (.reg R.link) .sub (.lit 1))) ::
  .branch ⟨.reg R.link, .ge, .lit 5100⟩ Label.decimal.bytes ::
  next_field

def quotient : Cursor :=
  .branch ⟨.reg R.val, .lt, .load (.reg R.link)⟩ Label.write.bytes ::
  .scalar (.assign R.val (.bin (.reg R.val) .sub (.load (.reg R.link)))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.lit 1))) ::
  .jump Label.quotient.bytes ::
  .label Label.write.bytes ::
  write

def decimal : Cursor :=
  .scalar (.assign R.ch (.lit 48)) ::
  .label Label.quotient.bytes ::
  quotient

def highest : Cursor :=
  .branch ⟨.reg R.link, .eq, .lit 5119⟩ Label.decimal.bytes ::
  .branch ⟨.load (.bin (.reg R.link) .add (.lit 1)), .gt, .reg R.val⟩ Label.decimal.bytes ::
  .scalar (.assign R.link (.bin (.reg R.link) .add (.lit 1))) ::
  .jump Label.highest.bytes ::
  .label Label.decimal.bytes ::
  decimal

def separate : Cursor :=
  .branch ⟨.reg R.cursor, .ge, .reg R.start⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.cursor) (.reg R.ch)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 1))) ::
  .scalar (.assign R.link (.lit 5100)) ::
  .label Label.highest.bytes ::
  highest

def space : Cursor :=
  .scalar (.assign R.ch (.lit 32)) ::
  .label Label.separate.bytes ::
  separate

def opcode : Cursor :=
  .scalar (.assign R.field (.reg R.p)) ::
  .scalar (.assign R.val (.load (.reg R.field))) ::
  .scalar (.assign R.ch (.lit 10)) ::
  .jump Label.separate.bytes ::
  .label Label.space.bytes ::
  space

def backward : Cursor :=
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 2)) (.bin (.load (.bin (.reg R.p) .add (.lit 100000))) .sub (.load (.bin (.reg R.target) .add (.lit 100000))))) ::
  .label Label.opcode.bytes ::
  opcode

def forward : Cursor :=
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 2)) (.bin (.load (.bin (.reg R.target) .add (.lit 100000))) .sub (.load (.bin (.reg R.p) .add (.lit 100000))))) ::
  .jump Label.opcode.bytes ::
  .label Label.backward.bytes ::
  backward

def row : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.pc⟩ Label.publish.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 7⟩ Label.opcode.bytes ::
  .scalar (.assign R.name (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .branch ⟨.reg R.name, .eq, .lit 0⟩ Label.opcode.bytes ::
  .scalar (.assign R.target (.load (.bin (.reg R.name) .add (.lit 4)))) ::
  .branch ⟨.reg R.target, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.target, .lt, .reg R.p⟩ Label.backward.bytes ::
  forward

def header : Cursor :=
  .scalar (.store (.lit 524285) (.bin (.reg R.cursor) .sub (.lit 1048576))) ::
  .scalar (.assign R.start (.bin (.reg R.cursor) .add (.lit 131072))) ::
  .scalar (.store (.reg R.cursor) (.lit 65)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 1))) ::
  .scalar (.assign R.val (.reg R.count)) ::
  .scalar (.assign R.p (.lit 10000)) ::
  .scalar (.assign R.field (.bin (.reg R.p) .sub (.lit 1))) ::
  .jump Label.space.bytes ::
  .label Label.row.bytes ::
  row

def power : Cursor :=
  .scalar (.store (.reg R.link) (.reg R.val)) ::
  .branch ⟨.reg R.link, .eq, .lit 5119⟩ Label.header.bytes ::
  .scalar (.assign R.twice (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.quad (.bin (.reg R.twice) .add (.reg R.twice))) ::
  .scalar (.assign R.val (.bin (.bin (.reg R.quad) .add (.reg R.quad)) .add (.reg R.twice))) ::
  .scalar (.assign R.link (.bin (.reg R.link) .add (.lit 1))) ::
  .jump Label.power.bytes ::
  .label Label.header.bytes ::
  header

def powers : Cursor :=
  .scalar (.assign R.link (.lit 5100)) ::
  .scalar (.assign R.val (.lit 1)) ::
  .label Label.power.bytes ::
  power

def index : Cursor :=
  .scalar (.store (.bin (.reg R.p) .add (.lit 100000)) (.reg R.count)) ::
  .branch ⟨.reg R.p, .eq, .reg R.pc⟩ Label.powers.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .scalar (.assign R.count (.bin (.reg R.count) .add (.lit 1))) ::
  .jump Label.index.bytes ::
  .label Label.powers.bytes ::
  powers

def finish : Cursor :=
  .branch ⟨.reg R.pc, .eq, .reg R.gap⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 10000)) ::
  .scalar (.assign R.count (.lit 0)) ::
  .label Label.index.bytes ::
  index

def jump_row : Cursor :=
  .scalar (.store (.reg R.pc) (.lit 7)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.name)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.next_line.bytes ::
  .label Label.finish.bytes ::
  finish

def jump : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .eq, .lit 0⟩ Label.halt.bytes ::
  jump_row

def inverted : Cursor :=
  .scalar (.store (.reg R.pc) (.lit 7)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.lit 2)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .label Label.jump.bytes ::
  jump

def branch : Cursor :=
  .scalar (.store (.reg R.pc) (.lit 6)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.tmp)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 2)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .branch ⟨.reg R.cmp, .lt, .lit 160⟩ Label.jump.bytes ::
  inverted

def equality : Cursor :=
  .branch ⟨.reg R.tmp, .ge, .lit 26⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.pc) (.lit 2)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.bin (.reg R.tmp) .add (.lit 1))) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 4)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 5)) (.reg R.tmp)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 6)) (.reg R.tmp)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 7)) (.bin (.reg R.tmp) .add (.lit 1))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 8))) ::
  .label Label.branch.bytes ::
  branch

def subtract : Cursor :=
  .scalar (.store (.reg R.pc) (.lit 2)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.tmp)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.reg R.left)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .branch ⟨.reg R.cmp, .eq, .lit 133⟩ Label.equality.bytes ::
  .branch ⟨.reg R.cmp, .ne, .lit 161⟩ Label.branch.bytes ::
  .label Label.equality.bytes ::
  equality

def swap : Cursor :=
  .scalar (.assign R.item (.reg R.target)) ::
  .scalar (.assign R.target (.reg R.left)) ::
  .scalar (.assign R.left (.reg R.item)) ::
  .label Label.subtract.bytes ::
  subtract

def test : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .load (.lit 1500006)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.tmp, .ge, .lit 27⟩ Label.halt.bytes ::
  .branch ⟨.reg R.cmp, .eq, .lit 60⟩ Label.swap.bytes ::
  .branch ⟨.reg R.cmp, .ne, .lit 162⟩ Label.subtract.bytes ::
  .label Label.swap.bytes ::
  swap

def right : Cursor :=
  .scalar (.assign R.mode (.lit 4)) ::
  .jump Label.expression.bytes ::
  .label Label.test.bytes ::
  test

def equals : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 61⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.cmp (.bin (.reg R.cmp) .add (.lit 100))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .label Label.right.bytes ::
  right

def order : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 61⟩ Label.right.bytes ::
  .label Label.equals.bytes ::
  equals

def comparison : Cursor :=
  .scalar (.assign R.target (.reg R.left)) ::
  .scalar (.assign R.cmp (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.reg R.cmp, .eq, .lit 33⟩ Label.equals.bytes ::
  .branch ⟨.reg R.cmp, .eq, .lit 61⟩ Label.equals.bytes ::
  .branch ⟨.reg R.cmp, .eq, .lit 60⟩ Label.order.bytes ::
  .branch ⟨.reg R.cmp, .ne, .lit 62⟩ Label.halt.bytes ::
  .label Label.order.bytes ::
  order

def reserved : Cursor :=
  .branch ⟨.reg R.op, .ne, .lit 16⟩ Label.next_line.bytes ::
  .scalar (.assign R.gap (.reg R.pc)) ::
  .jump Label.next_line.bytes ::
  .label Label.comparison.bytes ::
  comparison

def slot : Cursor :=
  .branch ⟨.reg R.pc, .ge, .lit 75536⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.pc) (.lit 5)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .scalar (.assign R.link (.bin (.reg R.link) .sub (.lit 1))) ::
  .branch ⟨.reg R.link, .ne, .lit 0⟩ Label.slot.bytes ::
  reserved

def record : Cursor :=
  .scalar (.store (.reg R.cursor) (.reg R.op)) ::
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 1)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 2)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 3)) (.reg R.item)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 4))) ::
  .label Label.slot.bytes ::
  slot

def reserve : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 10⟩ Label.halt.bytes ::
  record

def memory_op : Cursor :=
  .scalar (.assign R.link (.lit 8)) ::
  .scalar (.assign R.item (.lit 0)) ::
  .label Label.reserve.bytes ::
  reserve

def checked : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.reg R.op, .eq, .lit 20⟩ Label.memory_op.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .label Label.memory_op.bytes ::
  memory_op

def transfer : Cursor :=
  .branch ⟨.reg R.p, .ne, .bin (.reg R.start) .add (.lit 3)⟩ Label.checked.bytes ::
  .branch ⟨.load (.reg R.start), .ne, .lit 1⟩ Label.checked.bytes ::
  .scalar (.assign R.val (.load (.bin (.reg R.start) .add (.lit 2)))) ::
  .branch ⟨.reg R.val, .gt, .lit 16777212⟩ Label.halt.bytes ::
  .branch ⟨.reg R.val, .lt, .lit 4093⟩ Label.checked.bytes ::
  .branch ⟨.reg R.val, .lt, .lit 4608⟩ Label.halt.bytes ::
  .label Label.checked.bytes ::
  checked

def vector_store : Cursor :=
  .scalar (.assign R.target (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 33))) ::
  .scalar (.assign R.op (.lit 21)) ::
  .label Label.transfer.bytes ::
  transfer

def vector_load : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 93⟩ Label.halt.bytes ::
  .scalar (.assign R.op (.lit 20)) ::
  .jump Label.transfer.bytes ::
  .label Label.vector_store.bytes ::
  vector_store

def vector_address : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.mode (.lit 5)) ::
  .jump Label.expression.bytes ::
  .label Label.vector_load.bytes ::
  vector_load

def single : Cursor :=
  .scalar (.assign R.link (.lit 1)) ::
  .jump Label.reserve.bytes ::
  .label Label.vector_address.bytes ::
  vector_address

def broadcast : Cursor :=
  .scalar (.assign R.op (.lit 19)) ::
  .scalar (.assign R.item (.lit 0)) ::
  .label Label.single.bytes ::
  single

def scalar_value : Cursor :=
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .lit 10⟩ Label.halt.bytes ::
  .scalar (.assign R.mode (.lit 6)) ::
  .jump Label.expression.bytes ::
  .label Label.broadcast.bytes ::
  broadcast

def complement : Cursor :=
  .scalar (.assign R.name (.load (.bin (.reg R.p) .add (.lit 3)))) ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .lt, .lit 33⟩ Label.halt.bytes ::
  .scalar (.assign R.left (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 33))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .scalar (.assign R.op (.lit 18)) ::
  .scalar (.assign R.item (.lit 0)) ::
  .jump Label.single.bytes ::
  .label Label.scalar_value.bytes ::
  scalar_value

def vector_rhs : Cursor :=
  .scalar (.assign R.name (.load (.bin (.reg R.p) .add (.lit 3)))) ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .lt, .lit 33⟩ Label.halt.bytes ::
  .scalar (.assign R.item (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 33))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .jump Label.single.bytes ::
  .label Label.complement.bytes ::
  complement

def shift : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.load (.reg R.p), .ne, .reg R.ch⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  .label Label.vector_rhs.bytes ::
  vector_rhs

def vector_binary : Cursor :=
  .scalar (.assign R.op (.lit 22)) ::
  .branch ⟨.reg R.ch, .eq, .lit 43⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 23)) ::
  .branch ⟨.reg R.ch, .eq, .lit 45⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 24)) ::
  .branch ⟨.reg R.ch, .eq, .lit 42⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 25)) ::
  .branch ⟨.reg R.ch, .eq, .lit 38⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 26)) ::
  .branch ⟨.reg R.ch, .eq, .lit 124⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 27)) ::
  .branch ⟨.reg R.ch, .eq, .lit 94⟩ Label.vector_rhs.bytes ::
  .scalar (.assign R.op (.lit 28)) ::
  .branch ⟨.reg R.ch, .eq, .lit 60⟩ Label.shift.bytes ::
  .scalar (.assign R.op (.lit 29)) ::
  .branch ⟨.reg R.ch, .ne, .lit 62⟩ Label.halt.bytes ::
  .label Label.shift.bytes ::
  shift

def vector_operator : Cursor :=
  .scalar (.assign R.left (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 33))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .scalar (.assign R.op (.lit 17)) ::
  .scalar (.assign R.item (.lit 0)) ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.single.bytes ::
  vector_binary

def vector_assignment : Cursor :=
  .scalar (.assign R.target (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 33))) ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .lit 61⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .branch ⟨.reg R.name, .eq, .lit 91⟩ Label.vector_address.bytes ::
  .branch ⟨.reg R.name, .eq, .lit 126⟩ Label.complement.bytes ::
  .branch ⟨.reg R.name, .eq, .lit 1⟩ Label.scalar_value.bytes ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .lt, .lit 33⟩ Label.scalar_value.bytes ::
  vector_operator

def store : Cursor :=
  .scalar (.store (.reg R.pc) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .jump Label.next_line.bytes ::
  .label Label.vector_assignment.bytes ::
  vector_assignment

def scalar_store : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.target (.reg R.left)) ::
  .scalar (.assign R.mode (.lit 2)) ::
  .jump Label.assignment.bytes ::
  .label Label.store.bytes ::
  store

def address : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 93⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .lit 61⟩ Label.halt.bytes ::
  .scalar (.assign R.name (.load (.bin (.reg R.p) .add (.lit 6)))) ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.scalar_store.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ge, .lit 33⟩ Label.vector_store.bytes ::
  .label Label.scalar_store.bytes ::
  scalar_store

def copy : Cursor :=
  .branch ⟨.reg R.tmp, .ge, .lit 27⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.pc) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.tmp)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 4)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 5)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 6)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 7)) (.reg R.tmp)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 8))) ::
  .jump Label.next_line.bytes ::
  .label Label.address.bytes ::
  address

def result : Cursor :=
  .branch ⟨.reg R.mode, .eq, .lit 1⟩ Label.address.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 2⟩ Label.store.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 3⟩ Label.comparison.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.test.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 5⟩ Label.vector_load.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 6⟩ Label.broadcast.bytes ::
  copy

def operator : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.atom.bytes ::
  .label Label.result.bytes ::
  result

def write_slot : Cursor :=
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.item)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .jump Label.combine.bytes ::
  .label Label.operator.bytes ::
  operator

def write_target : Cursor :=
  .scalar (.store (.bin (.reg R.pc) .add (.lit 1)) (.reg R.target)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 4))) ::
  .jump Label.next_line.bytes ::
  .label Label.write_slot.bytes ::
  write_slot

def write_value : Cursor :=
  .branch ⟨.reg R.mode, .ne, .lit 0⟩ Label.write_slot.bytes ::
  .branch ⟨.reg R.sp, .ne, .lit 5200⟩ Label.write_slot.bytes ::
  .branch ⟨.reg R.op, .ne, .lit 0⟩ Label.write_slot.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 10⟩ Label.write_slot.bytes ::
  write_target

def pop : Cursor :=
  .scalar (.assign R.sp (.bin (.reg R.sp) .sub (.lit 3))) ::
  .scalar (.assign R.left (.load (.reg R.sp))) ::
  .scalar (.assign R.op (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .scalar (.assign R.dst (.load (.bin (.reg R.sp) .add (.lit 2)))) ::
  .label Label.write_value.bytes ::
  write_value

def close : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 93⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.reg R.dst, .ge, .lit 27⟩ Label.halt.bytes ::
  .scalar (.assign R.item (.reg R.dst)) ::
  .scalar (.assign R.tmp (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.store (.reg R.pc) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  pop

def «first» : Cursor :=
  .scalar (.assign R.left (.reg R.item)) ::
  .scalar (.assign R.op (.lit 1)) ::
  .branch ⟨.load (.reg R.p), .eq, .lit 43⟩ Label.operator.bytes ::
  .scalar (.assign R.op (.lit 2)) ::
  .branch ⟨.load (.reg R.p), .eq, .lit 45⟩ Label.operator.bytes ::
  .branch ⟨.reg R.sp, .eq, .lit 5200⟩ Label.result.bytes ::
  close

def combine : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 0⟩ Label.first.bytes ::
  .branch ⟨.reg R.dst, .ge, .lit 27⟩ Label.halt.bytes ::
  .scalar (.assign R.tmp (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.store (.reg R.pc) (.reg R.op)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.reg R.item)) ::
  .scalar (.assign R.item (.reg R.dst)) ::
  .scalar (.assign R.op (.lit 0)) ::
  .jump Label.write_value.bytes ::
  .label Label.first.bytes ::
  «first»

def «constant» : Cursor :=
  .branch ⟨.reg R.tmp, .ge, .lit 27⟩ Label.halt.bytes ::
  .scalar (.assign R.item (.reg R.tmp)) ::
  .scalar (.assign R.tmp (.bin (.reg R.tmp) .add (.lit 1))) ::
  .scalar (.store (.reg R.pc) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 2)) (.load (.bin (.reg R.p) .sub (.lit 1)))) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 3)) (.lit 0)) ::
  .jump Label.write_value.bytes ::
  .label Label.combine.bytes ::
  combine

def «open» : Cursor :=
  .branch ⟨.reg R.sp, .ge, .lit 5248⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.sp) (.reg R.left)) ::
  .scalar (.store (.bin (.reg R.sp) .add (.lit 1)) (.reg R.op)) ::
  .scalar (.store (.bin (.reg R.sp) .add (.lit 2)) (.reg R.dst)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 3))) ::
  .jump Label.begin_expr.bytes ::
  .label Label.constant.bytes ::
  «constant»

def register_atom : Cursor :=
  .scalar (.assign R.item (.bin (.load (.bin (.reg R.item) .add (.lit 3))) .sub (.lit 1))) ::
  .jump Label.combine.bytes ::
  .label Label.open.bytes ::
  «open»

def atom : Cursor :=
  .branch ⟨.reg R.pc, .ge, .lit 75536⟩ Label.halt.bytes ::
  .scalar (.assign R.item (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.reg R.item, .eq, .lit 91⟩ Label.open.bytes ::
  .branch ⟨.reg R.item, .eq, .lit 1⟩ Label.constant.bytes ::
  .branch ⟨.reg R.item, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.item) .add (.lit 3)), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.item) .add (.lit 3)), .ge, .lit 33⟩ Label.halt.bytes ::
  register_atom

def begin_expr : Cursor :=
  .scalar (.assign R.dst (.reg R.tmp)) ::
  .scalar (.assign R.left (.lit 0)) ::
  .scalar (.assign R.op (.lit 0)) ::
  .label Label.atom.bytes ::
  atom

def expression : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.sp (.lit 5200)) ::
  .label Label.begin_expr.bytes ::
  begin_expr

def assignment : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 61⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .label Label.expression.bytes ::
  expression

def condition : Cursor :=
  .scalar (.assign R.mode (.lit 3)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .eq, .lit 0⟩ Label.halt.bytes ::
  .jump Label.expression.bytes ::
  .label Label.assignment.bytes ::
  assignment

def store_address : Cursor :=
  .scalar (.assign R.mode (.lit 1)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.expression.bytes ::
  .label Label.condition.bytes ::
  condition

def «label» : Cursor :=
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 4)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 4)), .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 4)) (.reg R.pc)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .jump Label.next_line.bytes ::
  .label Label.store_address.bytes ::
  store_address

def scalar_assignment : Cursor :=
  .scalar (.assign R.target (.bin (.load (.bin (.reg R.name) .add (.lit 3))) .sub (.lit 1))) ::
  .scalar (.assign R.mode (.lit 0)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.assignment.bytes ::
  .label Label.label.bytes ::
  «label»

def dispatch : Cursor :=
  .scalar (.assign R.tmp (.reg R.count)) ::
  .branch ⟨.reg R.name, .eq, .lit 91⟩ Label.store_address.bytes ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .eq, .lit 58⟩ Label.label.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500006)⟩ Label.jump.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500003)⟩ Label.condition.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ge, .lit 33⟩ Label.vector_assignment.bytes ::
  scalar_assignment

def next_line : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 10⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .branch ⟨.reg R.pc, .ge, .lit 75536⟩ Label.halt.bytes ::
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .branch ⟨.reg R.name, .eq, .lit 0⟩ Label.finish.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  dispatch

def scalar_only : Cursor :=
  .branch ⟨.reg R.count, .eq, .lit 0⟩ Label.halt.bytes ::
  .label Label.next_line.bytes ::
  next_line

def vector_init : Cursor :=
  .branch ⟨.reg R.target, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.op (.lit 16)) ::
  .scalar (.assign R.left (.lit 0)) ::
  .scalar (.assign R.item (.lit 0)) ::
  .scalar (.assign R.link (.bin (.lit 10) .add (.reg R.target))) ::
  .jump Label.reserve.bytes ::
  .label Label.scalar_only.bytes ::
  scalar_only

def bind_vector : Cursor :=
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.bin (.lit 33) .add (.reg R.target))) ::
  .scalar (.assign R.target (.bin (.reg R.target) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.vector_list.bytes ::
  .label Label.vector_init.bytes ::
  vector_init

def vector_list : Cursor :=
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .branch ⟨.reg R.name, .eq, .lit 10⟩ Label.vector_init.bytes ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500000)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500003)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500006)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.target, .ge, .lit 16⟩ Label.halt.bytes ::
  bind_vector

def vectors : Cursor :=
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .load (.lit 1500009)⟩ Label.scalar_only.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 6)), .eq, .lit 61⟩ Label.scalar_only.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 6)), .eq, .lit 58⟩ Label.scalar_only.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .scalar (.assign R.target (.lit 0)) ::
  .label Label.vector_list.bytes ::
  vector_list

def program : Cursor :=
  .scalar (.assign R.pc (.lit 10000)) ::
  .scalar (.assign R.cursor (.lit 1048576)) ::
  .scalar (.assign R.gap (.reg R.pc)) ::
  vectors

def bind_register : Cursor :=
  .scalar (.assign R.count (.bin (.reg R.count) .add (.lit 1))) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.reg R.count)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .jump Label.register_list.bytes ::
  .label Label.program.bytes ::
  program

def register_list : Cursor :=
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .branch ⟨.reg R.name, .eq, .lit 10⟩ Label.program.bytes ::
  .branch ⟨.reg R.name, .lt, .lit 2000000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500000)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500003)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.name, .eq, .load (.lit 1500006)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.count, .ge, .lit 26⟩ Label.halt.bytes ::
  bind_register

def declaration : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .load (.lit 1500000)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.count (.lit 0)) ::
  .label Label.register_list.bytes ::
  register_list

def terminated : Cursor :=
  .scalar (.store (.reg R.cursor) (.lit 0)) ::
  .scalar (.assign R.p (.lit 1500012)) ::
  declaration

def final_lf : Cursor :=
  .scalar (.store (.reg R.cursor) (.lit 10)) ::
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 3))) ::
  .label Label.terminated.bytes ::
  terminated

def parse : Cursor :=
  .branch ⟨.reg R.cursor, .eq, .reg R.start⟩ Label.terminated.bytes ::
  final_lf

def start_source : Cursor :=
  .scalar (.assign R.p (.lit 524288)) ::
  .jump Label.scan.bytes ::
  .label Label.parse.bytes ::
  parse

def end_text : Cursor :=
  .branch ⟨.reg R.p, .ne, .lit 5025⟩ Label.parse.bytes ::
  start_source

def token : Cursor :=
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 1)) (.reg R.gap)) ::
  .scalar (.assign R.cursor (.bin (.reg R.cursor) .add (.lit 3))) ::
  .scalar (.assign R.gap (.lit 0)) ::
  .jump Label.scan.bytes ::
  .label Label.end_text.bytes ::
  end_text

def literal : Cursor :=
  .scalar (.store (.reg R.cursor) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.cursor) .add (.lit 2)) (.reg R.val)) ::
  .label Label.token.bytes ::
  token

def accumulate : Cursor :=
  .scalar (.assign R.twice (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.quad (.bin (.reg R.twice) .add (.reg R.twice))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .sub (.lit 48))) ::
  .scalar (.assign R.val (.bin (.bin (.bin (.reg R.quad) .add (.reg R.quad)) .add (.reg R.twice)) .add (.reg R.ch))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.literal.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.digit.bytes ::
  .label Label.literal.bytes ::
  literal

def digit : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.count⟩ Label.halt.bytes ::
  .branch ⟨.reg R.val, .lt, .lit 1844674407370955161⟩ Label.accumulate.bytes ::
  .branch ⟨.reg R.val, .gt, .lit 1844674407370955161⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 53⟩ Label.halt.bytes ::
  .label Label.accumulate.bytes ::
  accumulate

def numeral : Cursor :=
  .scalar (.assign R.count (.bin (.reg R.p) .add (.lit 20))) ::
  .scalar (.assign R.val (.lit 0)) ::
  .label Label.digit.bytes ::
  digit

def symbol : Cursor :=
  .scalar (.store (.reg R.cursor) (.reg R.ch)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.token.bytes ::
  .label Label.numeral.bytes ::
  numeral

def line_feed : Cursor :=
  .branch ⟨.reg R.cursor, .eq, .reg R.start⟩ Label.skip.bytes ::
  .scalar (.assign R.start (.bin (.reg R.cursor) .add (.lit 3))) ::
  .scalar (.assign R.gap (.lit 0)) ::
  .scalar (.assign R.ch (.lit 10)) ::
  .label Label.symbol.bytes ::
  symbol

def comment : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.end_text.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 13⟩ Label.line_feed.bytes ::
  .branch ⟨.reg R.ch, .ne, .lit 10⟩ Label.comment.bytes ::
  .label Label.line_feed.bytes ::
  line_feed

def «skip» : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan.bytes ::
  .label Label.comment.bytes ::
  comment

def whitespace : Cursor :=
  .branch ⟨.reg R.cursor, .eq, .reg R.start⟩ Label.skip.bytes ::
  .scalar (.assign R.gap (.lit 1)) ::
  .label Label.skip.bytes ::
  «skip»

def punctuation : Cursor :=
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.end_text.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 35⟩ Label.comment.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.line_feed.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 13⟩ Label.line_feed.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 32⟩ Label.symbol.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.whitespace.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 13⟩ Label.halt.bytes ::
  .label Label.whitespace.bytes ::
  whitespace

def name_token : Cursor :=
  .scalar (.store (.reg R.cursor) (.reg R.name)) ::
  .jump Label.token.bytes ::
  .label Label.punctuation.bytes ::
  punctuation

def delimiter : Cursor :=
  .branch ⟨.reg R.link, .eq, .lit 5050⟩ Label.punctuation.bytes ::
  name_token

def matched : Cursor :=
  .scalar (.assign R.link (.bin (.reg R.name) .add (.lit 2))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.classify.bytes ::
  .label Label.delimiter.bytes ::
  delimiter

def fill_node : Cursor :=
  .scalar (.store (.reg R.name) (.reg R.ch)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 4)) (.lit 0)) ::
  .label Label.matched.bytes ::
  matched

def allocate : Cursor :=
  .scalar (.assign R.name (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 5))) ::
  .scalar (.store (.reg R.link) (.reg R.name)) ::
  fill_node

def sibling : Cursor :=
  .branch ⟨.reg R.name, .eq, .lit 0⟩ Label.allocate.bytes ::
  .branch ⟨.load (.reg R.name), .eq, .reg R.ch⟩ Label.matched.bytes ::
  .scalar (.assign R.link (.bin (.reg R.name) .add (.lit 1))) ::
  .scalar (.assign R.name (.load (.reg R.link))) ::
  .jump Label.sibling.bytes ::
  .label Label.allocate.bytes ::
  allocate

def letter : Cursor :=
  .scalar (.assign R.name (.load (.reg R.link))) ::
  .label Label.sibling.bytes ::
  sibling

def classify : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.delimiter.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 97⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 90⟩ Label.delimiter.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 65⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.delimiter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.delimiter.bytes ::
  .branch ⟨.reg R.link, .eq, .lit 5050⟩ Label.numeral.bytes ::
  .label Label.letter.bytes ::
  letter

def scan : Cursor :=
  .scalar (.assign R.link (.lit 5050)) ::
  .label Label.classify.bytes ::
  classify

def initialize_trie : Cursor :=
  .scalar (.store (.lit 5050) (.lit 0)) ::
  .scalar (.assign R.heap (.lit 2000000)) ::
  .scalar (.assign R.p (.lit 5000)) ::
  .scalar (.assign R.cursor (.lit 1500000)) ::
  .scalar (.assign R.gap (.lit 0)) ::
  .scalar (.assign R.start (.lit 1500012)) ::
  .label Label.scan.bytes ::
  scan

def keywords : Cursor :=
  .scalar (.store (.lit 5000) (.lit 114)) ::
  .scalar (.store (.lit 5001) (.lit 101)) ::
  .scalar (.store (.lit 5002) (.lit 103)) ::
  .scalar (.store (.lit 5003) (.lit 105)) ::
  .scalar (.store (.lit 5004) (.lit 115)) ::
  .scalar (.store (.lit 5005) (.lit 116)) ::
  .scalar (.store (.lit 5006) (.lit 101)) ::
  .scalar (.store (.lit 5007) (.lit 114)) ::
  .scalar (.store (.lit 5008) (.lit 115)) ::
  .scalar (.store (.lit 5009) (.lit 32)) ::
  .scalar (.store (.lit 5010) (.lit 105)) ::
  .scalar (.store (.lit 5011) (.lit 102)) ::
  .scalar (.store (.lit 5012) (.lit 32)) ::
  .scalar (.store (.lit 5013) (.lit 103)) ::
  .scalar (.store (.lit 5014) (.lit 111)) ::
  .scalar (.store (.lit 5015) (.lit 116)) ::
  .scalar (.store (.lit 5016) (.lit 111)) ::
  .scalar (.store (.lit 5017) (.lit 32)) ::
  .scalar (.store (.lit 5018) (.lit 118)) ::
  .scalar (.store (.lit 5019) (.lit 101)) ::
  .scalar (.store (.lit 5020) (.lit 99)) ::
  .scalar (.store (.lit 5021) (.lit 116)) ::
  .scalar (.store (.lit 5022) (.lit 111)) ::
  .scalar (.store (.lit 5023) (.lit 114)) ::
  .scalar (.store (.lit 5024) (.lit 115)) ::
  .scalar (.store (.lit 5025) (.lit 0)) ::
  initialize_trie

def span : Cursor :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.keywords.bytes ::
  .branch ⟨.reg R.p, .ge, .lit 655360⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .gt, .lit 127⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.span.bytes ::
  .label Label.keywords.bytes ::
  keywords

def entry : Cursor :=
  .scalar (.store (.lit 524285) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.assign R.p (.lit 524288)) ::
  .label Label.span.bytes ::
  span

end B

def Label.cursor : Label → Cursor
  | .span => B.span
  | .keywords => B.keywords
  | .scan => B.scan
  | .classify => B.classify
  | .letter => B.letter
  | .sibling => B.sibling
  | .allocate => B.allocate
  | .matched => B.matched
  | .delimiter => B.delimiter
  | .punctuation => B.punctuation
  | .whitespace => B.whitespace
  | .skip => B.skip
  | .comment => B.comment
  | .line_feed => B.line_feed
  | .symbol => B.symbol
  | .numeral => B.numeral
  | .digit => B.digit
  | .accumulate => B.accumulate
  | .literal => B.literal
  | .token => B.token
  | .end_text => B.end_text
  | .parse => B.parse
  | .terminated => B.terminated
  | .register_list => B.register_list
  | .program => B.program
  | .vector_list => B.vector_list
  | .vector_init => B.vector_init
  | .scalar_only => B.scalar_only
  | .next_line => B.next_line
  | .label => B.label
  | .store_address => B.store_address
  | .condition => B.condition
  | .assignment => B.assignment
  | .expression => B.expression
  | .begin_expr => B.begin_expr
  | .atom => B.atom
  | .open => B.open
  | .constant => B.constant
  | .combine => B.combine
  | .first => B.first
  | .write_value => B.write_value
  | .write_slot => B.write_slot
  | .operator => B.operator
  | .result => B.result
  | .address => B.address
  | .scalar_store => B.scalar_store
  | .store => B.store
  | .vector_assignment => B.vector_assignment
  | .shift => B.shift
  | .vector_rhs => B.vector_rhs
  | .complement => B.complement
  | .scalar_value => B.scalar_value
  | .broadcast => B.broadcast
  | .single => B.single
  | .vector_address => B.vector_address
  | .vector_load => B.vector_load
  | .vector_store => B.vector_store
  | .transfer => B.transfer
  | .checked => B.checked
  | .memory_op => B.memory_op
  | .reserve => B.reserve
  | .slot => B.slot
  | .comparison => B.comparison
  | .order => B.order
  | .equals => B.equals
  | .right => B.right
  | .test => B.test
  | .swap => B.swap
  | .subtract => B.subtract
  | .equality => B.equality
  | .branch => B.branch
  | .jump => B.jump
  | .finish => B.finish
  | .index => B.index
  | .powers => B.powers
  | .power => B.power
  | .header => B.header
  | .row => B.row
  | .backward => B.backward
  | .opcode => B.opcode
  | .space => B.space
  | .separate => B.separate
  | .highest => B.highest
  | .decimal => B.decimal
  | .quotient => B.quotient
  | .write => B.write
  | .advance => B.advance
  | .publish => B.publish
  | .halt => B.halt

/-- Zero-based command number of the label, counting labels but not comments. -/
def Label.position : Label → Nat
  | .span => 3
  | .keywords => 9
  | .scan => 42
  | .classify => 44
  | .letter => 54
  | .sibling => 56
  | .allocate => 62
  | .matched => 71
  | .delimiter => 75
  | .punctuation => 79
  | .whitespace => 88
  | .skip => 91
  | .comment => 94
  | .line_feed => 100
  | .symbol => 105
  | .numeral => 109
  | .digit => 112
  | .accumulate => 117
  | .literal => 126
  | .token => 129
  | .end_text => 134
  | .parse => 138
  | .terminated => 143
  | .register_list => 150
  | .program => 163
  | .vector_list => 172
  | .vector_init => 185
  | .scalar_only => 192
  | .next_line => 194
  | .label => 213
  | .store_address => 219
  | .condition => 223
  | .assignment => 228
  | .expression => 231
  | .begin_expr => 234
  | .atom => 238
  | .open => 249
  | .constant => 256
  | .combine => 264
  | .first => 274
  | .write_value => 293
  | .write_slot => 301
  | .operator => 305
  | .result => 308
  | .address => 326
  | .scalar_store => 332
  | .store => 337
  | .vector_assignment => 344
  | .shift => 376
  | .vector_rhs => 380
  | .complement => 387
  | .scalar_value => 396
  | .broadcast => 400
  | .single => 403
  | .vector_address => 406
  | .vector_load => 410
  | .vector_store => 414
  | .transfer => 417
  | .checked => 424
  | .memory_op => 428
  | .reserve => 431
  | .slot => 438
  | .comparison => 450
  | .order => 458
  | .equals => 460
  | .right => 465
  | .test => 468
  | .swap => 474
  | .subtract => 478
  | .equality => 486
  | .branch => 497
  | .jump => 509
  | .finish => 521
  | .index => 525
  | .powers => 531
  | .power => 534
  | .header => 542
  | .row => 551
  | .backward => 562
  | .opcode => 565
  | .space => 570
  | .separate => 572
  | .highest => 577
  | .decimal => 582
  | .quotient => 584
  | .write => 589
  | .advance => 600
  | .publish => 603
  | .halt => 605

set_option maxRecDepth 8192 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.position ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.position = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.RegisterGuest
