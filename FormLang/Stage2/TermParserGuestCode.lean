import FormLang.Stage2.NamedControlRun

/-!
# Resolved named-control commands of `bootstrap/parse.form`

The register numbers are declaration-order indices. Each `B` cursor is
an actual suffix of `B.entry`, not a separately executable block. Label
positions count source commands, **including** definitions, not ISA rows.
`TermParserGuestSource` checks this entire listing against the shipped source.
-/
namespace FormLang.Stage2.TermParserGuest
open NamedControl

abbrev St := NamedScalar.State 23
abbrev Cursor := List (Cmd 23)

namespace R
abbrev pc : Fin 23 := 0
abbrev tok : Fin 23 := 1
abbrev ch : Fin 23 := 2
abbrev val : Fin 23 := 3
abbrev key : Fin 23 := 4
abbrev heap : Fin 23 := 5
abbrev slot : Fin 23 := 6
abbrev start : Fin 23 := 7
abbrev spaced : Fin 23 := 8
abbrev tmp : Fin 23 := 9
abbrev tag : Fin 23 := 10
abbrev globals : Fin 23 := 11
abbrev decl : Fin 23 := 12
abbrev name : Fin 23 := 13
abbrev stack : Fin 23 := 14
abbrev scope : Fin 23 := 15
abbrev out : Fin 23 := 16
abbrev peak : Fin 23 := 17
abbrev app : Fin 23 := 18
abbrev n : Fin 23 := 19
abbrev budget : Fin 23 := 20
abbrev width : Fin 23 := 21
abbrev base : Fin 23 := 22
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "pc", octets% "tok", octets% "ch", octets% "val",
   octets% "key", octets% "heap", octets% "slot", octets% "start",
   octets% "spaced", octets% "tmp", octets% "tag", octets% "globals",
   octets% "decl", octets% "name", octets% "stack", octets% "scope",
   octets% "out", octets% "peak", octets% "app", octets% "n",
   octets% "budget", octets% "width", octets% "base"]

inductive Label where
  | lex | identifier | letter | find_child | new_child | child | classify | type_suffix |
  digit | level | definition | theorem_kw | by_kw | term_kw | product | abstraction | prop
  | type_kw | image_token | source_token | payload_token | quote_end | emit_image | space
  | colon | mapsTo | arrow | punctuation | emit_token | copy_image | source_span |
  copy_source | unpack | octet | read_bit | next_bit | begin_parse | action_limit |
  declaration | header | term_start | binder | domain | atom | lookup | globalVar | sort |
  write_atom | paren | paren_done | after_atom | applyApp | first | suffix | another |
  anonymous | domain_done | openBinder | lambda_body | body | body_done | wrap | returned
  | def_value | witness | witness_done | commit | finish | reflect | bind_fold |
  row_domain | row_arrow | bind_row | image_row | image_field | bit | one | digit_done |
  shift | emit_bit | emit_zero | apply_bit | apply_row | wrap_image | unknown | duplicate
  | deep | invalid | halt

def Label.bytes : Label → NamedParse.Bytes
  | .lex => octets% "lex"
  | .identifier => octets% "identifier"
  | .letter => octets% "letter"
  | .find_child => octets% "find_child"
  | .new_child => octets% "new_child"
  | .child => octets% "child"
  | .classify => octets% "classify"
  | .type_suffix => octets% "type_suffix"
  | .digit => octets% "digit"
  | .level => octets% "level"
  | .definition => octets% "definition"
  | .theorem_kw => octets% "theorem_kw"
  | .by_kw => octets% "by_kw"
  | .term_kw => octets% "term_kw"
  | .product => octets% "product"
  | .abstraction => octets% "abstraction"
  | .prop => octets% "prop"
  | .type_kw => octets% "type_kw"
  | .image_token => octets% "image_token"
  | .source_token => octets% "source_token"
  | .payload_token => octets% "payload_token"
  | .quote_end => octets% "quote_end"
  | .emit_image => octets% "emit_image"
  | .space => octets% "space"
  | .colon => octets% "colon"
  | .mapsTo => octets% "maps"
  | .arrow => octets% "arrow"
  | .punctuation => octets% "punctuation"
  | .emit_token => octets% "emit_token"
  | .copy_image => octets% "copy_image"
  | .source_span => octets% "source_span"
  | .copy_source => octets% "copy_source"
  | .unpack => octets% "unpack"
  | .octet => octets% "octet"
  | .read_bit => octets% "read_bit"
  | .next_bit => octets% "next_bit"
  | .begin_parse => octets% "begin_parse"
  | .action_limit => octets% "action_limit"
  | .declaration => octets% "declaration"
  | .header => octets% "header"
  | .term_start => octets% "term_start"
  | .binder => octets% "binder"
  | .domain => octets% "domain"
  | .atom => octets% "atom"
  | .lookup => octets% "lookup"
  | .globalVar => octets% "global"
  | .sort => octets% "sort"
  | .write_atom => octets% "write_atom"
  | .paren => octets% "paren"
  | .paren_done => octets% "paren_done"
  | .after_atom => octets% "after_atom"
  | .applyApp => octets% "apply"
  | .first => octets% "first"
  | .suffix => octets% "suffix"
  | .another => octets% "another"
  | .anonymous => octets% "anonymous"
  | .domain_done => octets% "domain_done"
  | .openBinder => octets% "open"
  | .lambda_body => octets% "lambda_body"
  | .body => octets% "body"
  | .body_done => octets% "body_done"
  | .wrap => octets% "wrap"
  | .returned => octets% "returned"
  | .def_value => octets% "def_value"
  | .witness => octets% "witness"
  | .witness_done => octets% "witness_done"
  | .commit => octets% "commit"
  | .finish => octets% "finish"
  | .reflect => octets% "reflect"
  | .bind_fold => octets% "bind_fold"
  | .row_domain => octets% "row_domain"
  | .row_arrow => octets% "row_arrow"
  | .bind_row => octets% "bind_row"
  | .image_row => octets% "image_row"
  | .image_field => octets% "image_field"
  | .bit => octets% "bit"
  | .one => octets% "one"
  | .digit_done => octets% "digit_done"
  | .shift => octets% "shift"
  | .emit_bit => octets% "emit_bit"
  | .emit_zero => octets% "emit_zero"
  | .apply_bit => octets% "apply_bit"
  | .apply_row => octets% "apply_row"
  | .wrap_image => octets% "wrap_image"
  | .unknown => octets% "unknown"
  | .duplicate => octets% "duplicate"
  | .deep => octets% "deep"
  | .invalid => octets% "invalid"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def invalid : Cursor :=
  .scalar (.store (.lit 524285) (.bin (.reg R.globals) .add (.lit 1))) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .label Label.halt.bytes :: halt

def deep : Cursor :=
  .scalar (.store (.lit 524286) (.lit 4)) ::
  .label Label.invalid.bytes :: invalid

def duplicate : Cursor :=
  .scalar (.store (.lit 524286) (.lit 3)) ::
  .jump Label.invalid.bytes ::
  .label Label.deep.bytes :: deep

def unknown : Cursor :=
  .scalar (.store (.lit 524286) (.lit 2)) ::
  .jump Label.invalid.bytes ::
  .label Label.duplicate.bytes :: duplicate

def wrap_image : Cursor :=
  .scalar (.store (.reg R.out) (.lit 5)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .sub (.lit 1))) ::
  .branch ⟨.reg R.ch, .ne, .lit 0⟩ Label.wrap_image.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .scalar (.assign R.tmp (.lit 0)) ::
  .jump Label.after_atom.bytes ::
  .label Label.unknown.bytes :: unknown

def apply_row : Cursor :=
  .scalar (.store (.reg R.out) (.lit 6)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .sub (.reg R.width))) ::
  .branch ⟨.reg R.pc, .ne, .lit 0⟩ Label.apply_row.bytes ::
  .scalar (.assign R.ch (.lit 7)) ::
  .label Label.wrap_image.bytes :: wrap_image

def next_row : Cursor :=
  .branch ⟨.reg R.pc, .lt, .load (.lit 4996)⟩ Label.image_row.bytes ::
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 1)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .label Label.apply_row.bytes :: apply_row

def apply_bit : Cursor :=
  .scalar (.store (.reg R.out) (.lit 6)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .sub (.lit 1))) ::
  .branch ⟨.reg R.ch, .ne, .lit 0⟩ Label.apply_bit.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.slot) .sub (.lit 1))) ::
  .branch ⟨.reg R.slot, .ne, .lit 0⟩ Label.image_field.bytes ::
  next_row

def emit_zero : Cursor :=
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 3)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.lit 1))) ::
  .label Label.apply_bit.bytes :: apply_bit

def emit_bit : Cursor :=
  .branch ⟨.reg R.start, .eq, .lit 5000⟩ Label.emit_zero.bytes ::
  .scalar (.assign R.start (.bin (.reg R.start) .sub (.lit 1))) ::
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.load (.reg R.start))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .jump Label.emit_bit.bytes ::
  .label Label.emit_zero.bytes :: emit_zero

def shift : Cursor :=
  .scalar (.assign R.val (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .sub (.lit 1))) ::
  .branch ⟨.reg R.key, .ne, .lit 0⟩ Label.bit.bytes ::
  .scalar (.assign R.ch (.bin (.reg R.start) .sub (.lit 5000))) ::
  .scalar (.assign R.n (.bin (.bin (.reg R.n) .add (.reg R.ch)) .add (.reg R.ch))) ::
  .branch ⟨.reg R.n, .gt, .reg R.budget⟩ Label.invalid.bytes ::
  .label Label.emit_bit.bytes :: emit_bit

def digit_done : Cursor :=
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .label Label.shift.bytes :: shift

def one : Cursor :=
  .scalar (.store (.reg R.start) (.lit 4)) ::
  .label Label.digit_done.bytes :: digit_done

def bit : Cursor :=
  .branch ⟨.reg R.val, .ge, .lit 9223372036854775808⟩ Label.one.bytes ::
  .branch ⟨.reg R.start, .eq, .lit 5000⟩ Label.shift.bytes ::
  .scalar (.store (.reg R.start) (.lit 5)) ::
  .jump Label.digit_done.bytes ::
  .label Label.one.bytes :: one

def image_field : Cursor :=
  .scalar (.assign R.val (.load (.bin (.reg R.base) .add (.reg R.pc)))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.ch (.lit 0)) ::
  .branch ⟨.reg R.val, .eq, .lit 0⟩ Label.emit_zero.bytes ::
  .scalar (.assign R.key (.lit 64)) ::
  .scalar (.assign R.start (.lit 5000)) ::
  .label Label.bit.bytes :: bit

def row_start : Cursor :=
  .branch ⟨.reg R.n, .gt, .reg R.budget⟩ Label.invalid.bytes ::
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 2)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.slot (.reg R.width)) ::
  .label Label.image_field.bytes :: image_field

def image_row : Cursor :=
  .scalar (.assign R.n (.bin (.bin (.bin (.reg R.n) .add (.lit 2)) .add (.reg R.width)) .add (.reg R.width))) ::
  row_start

def bind_row : Cursor :=
  .scalar (.store (.reg R.out) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 5)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 4)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 5)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 6))) ::
  .scalar (.assign R.pc (.lit 0)) ::
  .label Label.image_row.bytes :: image_row

def row_arrow : Cursor :=
  .scalar (.store (.reg R.out) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .branch ⟨.reg R.slot, .eq, .lit 0⟩ Label.bind_row.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.slot) .sub (.lit 1))) ::
  .jump Label.row_arrow.bytes ::
  .label Label.bind_row.bytes :: bind_row

def row_domain : Cursor :=
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.bin (.lit 5) .add (.reg R.slot))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 4))) ::
  .scalar (.assign R.slot (.bin (.reg R.slot) .add (.lit 1))) ::
  .branch ⟨.reg R.slot, .lt, .reg R.width⟩ Label.row_domain.bytes ::
  .scalar (.store (.reg R.out) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.bin (.lit 4) .add (.reg R.width))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 4)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 5)) (.bin (.lit 5) .add (.reg R.width))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 6))) ::
  .label Label.row_arrow.bytes :: row_arrow

def fold_start : Cursor :=
  .branch ⟨.reg R.n, .gt, .reg R.budget⟩ Label.invalid.bytes ::
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 4)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 5)) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 6)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 7)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 8)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 9)) (.lit 2)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 10)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 11)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 12)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 13)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 14)) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 15)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 16)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 17)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 18)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 19)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 20)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 21)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 22)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 23)) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 24)) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 25)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 26)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 27)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 28)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 29)) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 30)) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 31)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 32))) ::
  .scalar (.assign R.slot (.lit 0)) ::
  .label Label.row_domain.bytes :: row_domain

def bind_fold : Cursor :=
  .scalar (.store (.lit 4996) (.load (.bin (.lit 4999) .sub (.reg R.val)))) ::
  .scalar (.assign R.n (.bin (.bin (.bin (.bin (.reg R.n) .add (.lit 31)) .add (.reg R.width)) .add (.reg R.width)) .add (.reg R.width))) ::
  fold_start

def reflect : Cursor :=
  .scalar (.assign R.val (.load (.bin (.reg R.tok) .add (.lit 1)))) ::
  .scalar (.assign R.width (.lit 4)) ::
  .scalar (.assign R.base (.lit 8000000)) ::
  .branch ⟨.reg R.val, .eq, .lit 0⟩ Label.bind_fold.bytes ::
  .scalar (.assign R.width (.lit 1)) ::
  .scalar (.assign R.base (.lit 8600000)) ::
  .branch ⟨.reg R.val, .eq, .lit 1⟩ Label.bind_fold.bytes ::
  .scalar (.assign R.base (.lit 8800000)) ::
  .label Label.bind_fold.bytes :: bind_fold

def finish : Cursor :=
  .scalar (.store (.lit 1048576) (.reg R.n)) ::
  .scalar (.store (.lit 524285) (.reg R.globals)) ::
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.bin (.reg R.out) .sub (.lit 1048576))) ::
  .jump Label.halt.bytes ::
  .label Label.reflect.bytes :: reflect

def commit : Cursor :=
  .branch ⟨.reg R.n, .ge, .reg R.budget⟩ Label.invalid.bytes ::
  .scalar (.store (.reg R.out) (.reg R.decl)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .scalar (.assign R.globals (.bin (.reg R.globals) .add (.lit 1))) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.reg R.globals)) ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 0⟩ Label.finish.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .jump Label.declaration.bytes ::
  .label Label.finish.bytes :: finish

def witness_done : Cursor :=
  .branch ⟨.load (.reg R.tok), .eq, .lit 0⟩ Label.commit.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 10⟩ Label.invalid.bytes ::
  .label Label.commit.bytes :: commit

def witness : Cursor :=
  .scalar (.store (.reg R.stack) (.lit 2)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 4))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .jump Label.term_start.bytes ::
  .label Label.witness_done.bytes :: witness_done

def def_value : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 61⟩ Label.invalid.bytes ::
  .label Label.witness.bytes :: witness

def outer : Cursor :=
  .branch ⟨.reg R.scope, .ne, .lit 20000⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 2⟩ Label.witness_done.bytes ::
  .branch ⟨.reg R.decl, .eq, .lit 7⟩ Label.def_value.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 9⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 3)), .ne, .lit 11⟩ Label.invalid.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .jump Label.witness.bytes ::
  .label Label.def_value.bytes :: def_value

def returned : Cursor :=
  .branch ⟨.reg R.n, .gt, .reg R.budget⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.peak, .gt, .lit 128⟩ Label.deep.bytes ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .sub (.lit 4))) ::
  .scalar (.assign R.tag (.load (.reg R.stack))) ::
  .branch ⟨.reg R.tag, .eq, .lit 5⟩ Label.body_done.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 4⟩ Label.paren_done.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 3⟩ Label.domain_done.bytes ::
  outer

def wrap : Cursor :=
  .scalar (.assign R.peak (.bin (.reg R.peak) .add (.lit 1))) ::
  .label Label.returned.bytes :: returned

def body_done : Cursor :=
  .scalar (.assign R.scope (.bin (.reg R.scope) .sub (.lit 1))) ::
  .scalar (.store (.reg R.out) (.load (.bin (.reg R.stack) .add (.lit 3)))) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .branch ⟨.reg R.peak, .ge, .load (.bin (.reg R.stack) .add (.lit 1))⟩ Label.wrap.bytes ::
  .scalar (.assign R.peak (.load (.bin (.reg R.stack) .add (.lit 1)))) ::
  .label Label.wrap.bytes :: wrap

def body : Cursor :=
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .jump Label.term_start.bytes ::
  .label Label.body_done.bytes :: body_done

def lambda_body : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 62⟩ Label.invalid.bytes ::
  .label Label.body.bytes :: body

def binder_separator : Cursor :=
  .branch ⟨.load (.reg R.tok), .eq, .lit 45⟩ Label.body.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 40⟩ Label.domain.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 5⟩ Label.lambda_body.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 44⟩ Label.invalid.bytes ::
  .jump Label.body.bytes ::
  .label Label.lambda_body.bytes :: lambda_body

def openBinder : Cursor :=
  .scalar (.store (.reg R.scope) (.load (.bin (.reg R.stack) .add (.lit 2)))) ::
  .scalar (.assign R.scope (.bin (.reg R.scope) .add (.lit 1))) ::
  .scalar (.store (.reg R.out) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 1)) (.reg R.peak)) ::
  .scalar (.assign R.tag (.load (.bin (.reg R.stack) .add (.lit 3)))) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 4))) ::
  .branch ⟨.reg R.stack, .gt, .lit 10516⟩ Label.deep.bytes ::
  binder_separator

def domain_done : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 41⟩ Label.invalid.bytes ::
  .scalar (.store (.reg R.stack) (.lit 5)) ::
  .label Label.openBinder.bytes :: openBinder

def anonymous : Cursor :=
  .scalar (.store (.bin (.reg R.stack) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 3)) (.lit 4)) ::
  .scalar (.store (.reg R.stack) (.lit 5)) ::
  .jump Label.openBinder.bytes ::
  .label Label.domain_done.bytes :: domain_done

def another : Cursor :=
  .scalar (.assign R.app (.lit 1)) ::
  .jump Label.atom.bytes ::
  .label Label.anonymous.bytes :: anonymous

def suffix : Cursor :=
  .branch ⟨.reg R.peak, .gt, .lit 128⟩ Label.deep.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 45⟩ Label.anonymous.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 2)), .eq, .lit 0⟩ Label.returned.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 1⟩ Label.another.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 2⟩ Label.another.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 12⟩ Label.another.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 40⟩ Label.another.bytes ::
  .jump Label.returned.bytes ::
  .label Label.another.bytes :: another

def first : Cursor :=
  .scalar (.assign R.peak (.reg R.tmp)) ::
  .label Label.suffix.bytes :: suffix

def applyApp : Cursor :=
  .scalar (.assign R.peak (.bin (.reg R.peak) .add (.lit 1))) ::
  .scalar (.store (.reg R.out) (.lit 6)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .jump Label.suffix.bytes ::
  .label Label.first.bytes :: first

def after_atom : Cursor :=
  .branch ⟨.reg R.app, .eq, .lit 0⟩ Label.first.bytes ::
  .branch ⟨.reg R.peak, .ge, .reg R.tmp⟩ Label.applyApp.bytes ::
  .scalar (.assign R.peak (.reg R.tmp)) ::
  .label Label.applyApp.bytes :: applyApp

def paren_done : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 41⟩ Label.invalid.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .scalar (.assign R.tmp (.bin (.reg R.peak) .add (.lit 1))) ::
  .scalar (.assign R.peak (.load (.bin (.reg R.stack) .add (.lit 1)))) ::
  .scalar (.assign R.app (.load (.bin (.reg R.stack) .add (.lit 2)))) ::
  .label Label.after_atom.bytes :: after_atom

def paren : Cursor :=
  .scalar (.store (.reg R.stack) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 1)) (.reg R.peak)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 2)) (.reg R.app)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 4))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .jump Label.term_start.bytes ::
  .label Label.paren_done.bytes :: paren_done

def write_atom : Cursor :=
  .scalar (.store (.reg R.out) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.reg R.val)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 2))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .scalar (.assign R.tmp (.lit 0)) ::
  .jump Label.after_atom.bytes ::
  .label Label.paren.bytes :: paren

def sort : Cursor :=
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.val (.load (.bin (.reg R.tok) .add (.lit 1)))) ::
  .label Label.write_atom.bytes :: write_atom

def globalVar : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.val (.load (.bin (.reg R.val) .add (.lit 3)))) ::
  .branch ⟨.reg R.val, .eq, .lit 0⟩ Label.unknown.bytes ::
  .jump Label.write_atom.bytes ::
  .label Label.sort.bytes :: sort

def lookup : Cursor :=
  .branch ⟨.reg R.slot, .eq, .lit 20000⟩ Label.globalVar.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.slot) .sub (.lit 1))) ::
  .branch ⟨.load (.reg R.slot), .ne, .reg R.val⟩ Label.lookup.bytes ::
  .scalar (.assign R.tag (.lit 1)) ::
  .scalar (.assign R.val (.bin (.reg R.scope) .sub (.reg R.slot))) ::
  .jump Label.write_atom.bytes ::
  .label Label.globalVar.bytes :: globalVar

def atom : Cursor :=
  .branch ⟨.load (.reg R.tok), .eq, .lit 40⟩ Label.paren.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 2⟩ Label.sort.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 12⟩ Label.reflect.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 1⟩ Label.invalid.bytes ::
  .scalar (.assign R.val (.load (.bin (.reg R.tok) .add (.lit 1)))) ::
  .scalar (.assign R.slot (.reg R.scope)) ::
  .label Label.lookup.bytes :: lookup

def domain : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 40⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 3)), .ne, .lit 1⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 6)), .ne, .lit 58⟩ Label.invalid.bytes ::
  .scalar (.store (.reg R.stack) (.lit 3)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 2)) (.load (.bin (.reg R.tok) .add (.lit 4)))) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 3)) (.reg R.tag)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 4))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 9))) ::
  .jump Label.term_start.bytes ::
  .label Label.atom.bytes :: atom

def binder : Cursor :=
  .scalar (.assign R.tag (.load (.reg R.tok))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .label Label.domain.bytes :: domain

def term_start : Cursor :=
  .branch ⟨.reg R.stack, .gt, .lit 10516⟩ Label.deep.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 4⟩ Label.binder.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 5⟩ Label.binder.bytes ::
  .scalar (.assign R.app (.lit 0)) ::
  .jump Label.atom.bytes ::
  .label Label.binder.bytes :: binder

def header : Cursor :=
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 3)), .ne, .lit 1⟩ Label.invalid.bytes ::
  .scalar (.assign R.name (.load (.bin (.reg R.tok) .add (.lit 4)))) ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.duplicate.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 6)), .ne, .lit 58⟩ Label.invalid.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 9))) ::
  .scalar (.store (.reg R.stack) (.lit 1)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 4))) ::
  .label Label.term_start.bytes :: term_start

def declaration : Cursor :=
  .branch ⟨.reg R.globals, .ge, .lit 16384⟩ Label.invalid.bytes ::
  .scalar (.assign R.decl (.load (.reg R.tok))) ::
  .branch ⟨.reg R.decl, .eq, .lit 7⟩ Label.header.bytes ::
  .branch ⟨.reg R.decl, .ne, .lit 8⟩ Label.invalid.bytes ::
  .label Label.header.bytes :: header

def action_limit : Cursor :=
  .scalar (.assign R.tok (.lit 2300000)) ::
  .scalar (.assign R.stack (.lit 10000)) ::
  .scalar (.assign R.scope (.lit 20000)) ::
  .scalar (.assign R.out (.lit 1048577)) ::
  .scalar (.assign R.n (.lit 0)) ::
  .scalar (.assign R.peak (.lit 0)) ::
  .label Label.declaration.bytes :: declaration

def begin_parse : Cursor :=
  .branch ⟨.reg R.budget, .eq, .lit 131072⟩ Label.action_limit.bytes ::
  .scalar (.assign R.budget (.lit 524288)) ::
  .label Label.action_limit.bytes :: action_limit

def next_bit : Cursor :=
  .scalar (.assign R.val (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .sub (.lit 1))) ::
  .branch ⟨.reg R.key, .ne, .lit 0⟩ Label.read_bit.bytes ::
  .scalar (.store (.reg R.slot) (.reg R.ch)) ::
  .branch ⟨.reg R.slot, .ne, .reg R.base⟩ Label.octet.bytes ::
  .scalar (.assign R.base (.bin (.reg R.base) .add (.lit 4))) ::
  .branch ⟨.reg R.pc, .lt, .reg R.start⟩ Label.unpack.bytes ::
  .scalar (.store (.lit 4997) (.bin (.reg R.base) .sub (.lit 8800000))) ::
  .label Label.begin_parse.bytes :: begin_parse

def read_bit : Cursor :=
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.reg R.ch))) ::
  .branch ⟨.reg R.val, .lt, .lit 2147483648⟩ Label.next_bit.bytes ::
  .scalar (.assign R.val (.bin (.reg R.val) .sub (.lit 2147483648))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.lit 1))) ::
  .label Label.next_bit.bytes :: next_bit

def octet : Cursor :=
  .scalar (.assign R.slot (.bin (.reg R.slot) .sub (.lit 1))) ::
  .scalar (.assign R.ch (.lit 0)) ::
  .scalar (.assign R.key (.lit 8)) ::
  .label Label.read_bit.bytes :: read_bit

def unpack : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.val (.load (.reg R.pc))) ::
  .branch ⟨.reg R.val, .gt, .lit 4294967295⟩ Label.invalid.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.base) .add (.lit 4))) ::
  .label Label.octet.bytes :: octet

def copy_source : Cursor :=
  .scalar (.assign R.ch (.load (.bin (.bin (.reg R.pc) .add (.lit 1)) .add (.reg R.tmp)))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 255⟩ Label.invalid.bytes ::
  .scalar (.store (.bin (.lit 8600000) .add (.reg R.tmp)) (.reg R.ch)) ::
  .scalar (.assign R.tmp (.bin (.reg R.tmp) .add (.lit 1))) ::
  .branch ⟨.reg R.tmp, .lt, .load (.lit 4998)⟩ Label.copy_source.bytes ::
  .branch ⟨.load (.lit 4997), .eq, .lit 0⟩ Label.begin_parse.bytes ::
  .scalar (.assign R.pc (.bin (.bin (.reg R.pc) .add (.lit 1)) .add (.reg R.tmp))) ::
  .branch ⟨.load (.reg R.pc), .eq, .lit 0⟩ Label.invalid.bytes ::
  .branch ⟨.load (.reg R.pc), .gt, .lit 241664⟩ Label.invalid.bytes ::
  .scalar (.assign R.start (.bin (.reg R.pc) .add (.load (.reg R.pc)))) ::
  .scalar (.assign R.base (.lit 8800000)) ::
  .label Label.unpack.bytes :: unpack

def source_span : Cursor :=
  .scalar (.assign R.pc (.bin (.bin (.reg R.pc) .add (.lit 2)) .add (.reg R.tmp))) ::
  .scalar (.store (.lit 4998) (.load (.reg R.pc))) ::
  .branch ⟨.load (.lit 4998), .eq, .lit 0⟩ Label.invalid.bytes ::
  .branch ⟨.load (.lit 4998), .gt, .lit 131072⟩ Label.invalid.bytes ::
  .scalar (.assign R.tmp (.lit 0)) ::
  .label Label.copy_source.bytes :: copy_source

def copy_image : Cursor :=
  .branch ⟨.bin (.reg R.tmp) .add (.lit 4), .gt, .load (.lit 4999)⟩ Label.invalid.bytes ::
  .scalar (.store (.bin (.lit 8000000) .add (.reg R.tmp)) (.load (.bin (.bin (.reg R.pc) .add (.lit 2)) .add (.reg R.tmp)))) ::
  .scalar (.store (.bin (.lit 8000001) .add (.reg R.tmp)) (.load (.bin (.bin (.reg R.pc) .add (.lit 3)) .add (.reg R.tmp)))) ::
  .scalar (.store (.bin (.lit 8000002) .add (.reg R.tmp)) (.load (.bin (.bin (.reg R.pc) .add (.lit 4)) .add (.reg R.tmp)))) ::
  .scalar (.store (.bin (.lit 8000003) .add (.reg R.tmp)) (.load (.bin (.bin (.reg R.pc) .add (.lit 5)) .add (.reg R.tmp)))) ::
  .scalar (.assign R.tmp (.bin (.reg R.tmp) .add (.lit 4))) ::
  .branch ⟨.reg R.tmp, .lt, .load (.lit 4999)⟩ Label.copy_image.bytes ::
  .branch ⟨.load (.lit 4998), .ne, .lit 0⟩ Label.source_span.bytes ::
  .branch ⟨.load (.lit 4997), .eq, .lit 0⟩ Label.begin_parse.bytes ::
  .label Label.source_span.bytes :: source_span

def snapshot : Cursor :=
  .branch ⟨.load (.lit 4999), .eq, .lit 0⟩ Label.begin_parse.bytes ::
  .scalar (.store (.lit 4999) (.load (.bin (.reg R.pc) .add (.lit 1)))) ::
  .branch ⟨.load (.lit 4999), .eq, .lit 0⟩ Label.invalid.bytes ::
  .branch ⟨.load (.lit 4999), .gt, .lit 524288⟩ Label.invalid.bytes ::
  .scalar (.assign R.tmp (.lit 0)) ::
  .label Label.copy_image.bytes :: copy_image

def emit_token : Cursor :=
  .scalar (.store (.reg R.tok) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.tok) .add (.lit 1)) (.reg R.val)) ::
  .scalar (.store (.bin (.reg R.tok) .add (.lit 2)) (.reg R.spaced)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .scalar (.assign R.spaced (.lit 0)) ::
  .branch ⟨.reg R.tag, .ne, .lit 0⟩ Label.lex.bytes ::
  snapshot

def punctuation : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .label Label.emit_token.bytes :: emit_token

def arrow : Cursor :=
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .ne, .lit 62⟩ Label.invalid.bytes ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .label Label.punctuation.bytes :: punctuation

def mapsTo : Cursor :=
  .scalar (.assign R.tag (.lit 62)) ::
  .label Label.arrow.bytes :: arrow

def colon : Cursor :=
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .ne, .lit 61⟩ Label.punctuation.bytes ::
  .scalar (.assign R.tag (.lit 61)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .jump Label.punctuation.bytes ::
  .label Label.mapsTo.bytes :: mapsTo

def space : Cursor :=
  .scalar (.assign R.spaced (.lit 1)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .jump Label.lex.bytes ::
  .label Label.colon.bytes :: colon

def emit_image : Cursor :=
  .scalar (.store (.lit 4999) (.lit 1)) ::
  .scalar (.store (.bin (.lit 4999) .sub (.reg R.val)) (.lit 1)) ::
  .scalar (.assign R.tag (.lit 12)) ::
  .jump Label.emit_token.bytes ::
  .label Label.space.bytes :: space

def quote_end : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.emit_image.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.emit_image.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.emit_image.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 122⟩ Label.invalid.bytes ::
  .label Label.emit_image.bytes :: emit_image

def payload_token : Cursor :=
  .branch ⟨.bin (.reg R.pc) .add (.lit 8), .gt, .bin (.lit 524288) .add (.reg R.budget)⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 2)), .ne, .lit 97⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 3)), .ne, .lit 121⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 4)), .ne, .lit 108⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 5)), .ne, .lit 111⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 6)), .ne, .lit 97⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 7)), .ne, .lit 100⟩ Label.invalid.bytes ::
  .scalar (.assign R.val (.lit 2)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 8))) ::
  .label Label.quote_end.bytes :: quote_end

def source_token : Cursor :=
  .branch ⟨.bin (.reg R.pc) .add (.lit 7), .gt, .bin (.lit 524288) .add (.reg R.budget)⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 2)), .ne, .lit 111⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 3)), .ne, .lit 117⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 4)), .ne, .lit 114⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 5)), .ne, .lit 99⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 6)), .ne, .lit 101⟩ Label.invalid.bytes ::
  .scalar (.assign R.val (.lit 1)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 7))) ::
  .jump Label.quote_end.bytes ::
  .label Label.payload_token.bytes :: payload_token

def image_token : Cursor :=
  .branch ⟨.bin (.reg R.pc) .add (.lit 6), .gt, .bin (.lit 524288) .add (.reg R.budget)⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .eq, .lit 115⟩ Label.source_token.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .eq, .lit 112⟩ Label.payload_token.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .ne, .lit 105⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 2)), .ne, .lit 109⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 3)), .ne, .lit 97⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 4)), .ne, .lit 103⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 5)), .ne, .lit 101⟩ Label.invalid.bytes ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 6))) ::
  .jump Label.quote_end.bytes ::
  .label Label.source_token.bytes :: source_token

def type_kw : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.val (.lit 1)) ::
  .jump Label.emit_token.bytes ::
  .label Label.image_token.bytes :: image_token

def prop : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.val (.lit 0)) ::
  .jump Label.emit_token.bytes ::
  .label Label.type_kw.bytes :: type_kw

def abstraction : Cursor :=
  .scalar (.assign R.tag (.lit 5)) ::
  .jump Label.emit_token.bytes ::
  .label Label.prop.bytes :: prop

def product : Cursor :=
  .scalar (.assign R.tag (.lit 4)) ::
  .jump Label.emit_token.bytes ::
  .label Label.abstraction.bytes :: abstraction

def term_kw : Cursor :=
  .scalar (.assign R.tag (.lit 11)) ::
  .jump Label.emit_token.bytes ::
  .label Label.product.bytes :: product

def by_kw : Cursor :=
  .scalar (.assign R.tag (.lit 9)) ::
  .jump Label.emit_token.bytes ::
  .label Label.term_kw.bytes :: term_kw

def theorem_kw : Cursor :=
  .scalar (.assign R.tag (.lit 8)) ::
  .jump Label.emit_token.bytes ::
  .label Label.by_kw.bytes :: by_kw

def definition : Cursor :=
  .scalar (.assign R.tag (.lit 7)) ::
  .jump Label.emit_token.bytes ::
  .label Label.theorem_kw.bytes :: theorem_kw

def level : Cursor :=
  .scalar (.assign R.val (.bin (.reg R.val) .add (.lit 1))) ::
  .scalar (.assign R.tag (.lit 2)) ::
  .jump Label.emit_token.bytes ::
  .label Label.definition.bytes :: definition

def type_number : Cursor :=
  .branch ⟨.reg R.n, .gt, .lit 6⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 4)), .eq, .lit 48⟩ Label.invalid.bytes ::
  .scalar (.assign R.val (.bin (.load (.bin (.reg R.start) .add (.lit 4))) .sub (.lit 48))) ::
  .branch ⟨.reg R.n, .eq, .lit 5⟩ Label.level.bytes ::
  .scalar (.assign R.tmp (.bin (.reg R.val) .add (.reg R.val))) ::
  .scalar (.assign R.tmp (.bin (.reg R.tmp) .add (.reg R.tmp))) ::
  .scalar (.assign R.tmp (.bin (.reg R.tmp) .add (.reg R.tmp))) ::
  .scalar (.assign R.val (.bin (.bin (.bin (.bin (.reg R.tmp) .add (.reg R.val)) .add (.reg R.val)) .add (.load (.bin (.reg R.start) .add (.lit 5)))) .sub (.lit 48))) ::
  .branch ⟨.reg R.val, .gt, .lit 30⟩ Label.invalid.bytes ::
  .label Label.level.bytes :: level

def digit : Cursor :=
  .branch ⟨.load (.reg R.slot), .lt, .lit 48⟩ Label.emit_token.bytes ::
  .branch ⟨.load (.reg R.slot), .gt, .lit 57⟩ Label.emit_token.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.slot) .add (.lit 1))) ::
  .branch ⟨.reg R.slot, .lt, .reg R.pc⟩ Label.digit.bytes ::
  type_number

def type_suffix : Cursor :=
  .branch ⟨.reg R.n, .lt, .lit 5⟩ Label.emit_token.bytes ::
  .branch ⟨.load (.reg R.start), .ne, .lit 84⟩ Label.emit_token.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 1)), .ne, .lit 121⟩ Label.emit_token.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 2)), .ne, .lit 112⟩ Label.emit_token.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 3)), .ne, .lit 101⟩ Label.emit_token.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.start) .add (.lit 4))) ::
  .label Label.digit.bytes :: digit

def classify : Cursor :=
  .scalar (.assign R.tag (.lit 1)) ::
  .scalar (.assign R.n (.bin (.reg R.pc) .sub (.reg R.start))) ::
  .branch ⟨.reg R.n, .gt, .lit 7⟩ Label.type_suffix.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 1651430⟩ Label.definition.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 513774154724077⟩ Label.theorem_kw.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 12665⟩ Label.by_kw.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 244939117⟩ Label.term_kw.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 3534730327660⟩ Label.product.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 1686254⟩ Label.abstraction.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 169654256⟩ Label.prop.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 178157669⟩ Label.type_kw.bytes ::
  .label Label.type_suffix.bytes :: type_suffix

def child : Cursor :=
  .scalar (.assign R.val (.reg R.slot)) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 122⟩ Label.letter.bytes ::
  .label Label.classify.bytes :: classify

def new_child : Cursor :=
  .scalar (.assign R.slot (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 4))) ::
  .scalar (.store (.reg R.slot) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.slot) .add (.lit 1)) (.load (.reg R.val))) ::
  .scalar (.store (.bin (.reg R.slot) .add (.lit 2)) (.reg R.ch)) ::
  .scalar (.store (.bin (.reg R.slot) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.reg R.val) (.reg R.slot)) ::
  .label Label.child.bytes :: child

def find_child : Cursor :=
  .branch ⟨.reg R.slot, .eq, .lit 0⟩ Label.new_child.bytes ::
  .branch ⟨.load (.bin (.reg R.slot) .add (.lit 2)), .eq, .reg R.ch⟩ Label.child.bytes ::
  .scalar (.assign R.slot (.load (.bin (.reg R.slot) .add (.lit 1)))) ::
  .jump Label.find_child.bytes ::
  .label Label.new_child.bytes :: new_child

def letter : Cursor :=
  .branch ⟨.reg R.pc, .ge, .bin (.lit 524288) .add (.reg R.budget)⟩ Label.invalid.bytes ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.bin (.reg R.key) .add (.reg R.key)) .add (.reg R.ch))) ::
  .scalar (.assign R.slot (.load (.reg R.val))) ::
  .label Label.find_child.bytes :: find_child

def identifier : Cursor :=
  .scalar (.assign R.start (.reg R.pc)) ::
  .scalar (.assign R.val (.lit 4700000)) ::
  .scalar (.assign R.key (.lit 0)) ::
  .label Label.letter.bytes :: letter

def dispatch : Cursor :=
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.emit_token.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 40⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 41⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 44⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 58⟩ Label.colon.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 45⟩ Label.arrow.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 61⟩ Label.mapsTo.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.identifier.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 64⟩ Label.image_token.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.identifier.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.invalid.bytes ::
  .label Label.identifier.bytes :: identifier

def lex : Cursor :=
  .branch ⟨.reg R.pc, .gt, .bin (.lit 524288) .add (.reg R.budget)⟩ Label.invalid.bytes ::
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.space.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 9⟩ Label.space.bytes ::
  .scalar (.assign R.val (.lit 0)) ::
  .scalar (.assign R.tag (.reg R.ch)) ::
  dispatch

def entry : Cursor :=
  .scalar (.assign R.pc (.lit 524288)) ::
  .scalar (.assign R.tok (.lit 2300000)) ::
  .scalar (.assign R.heap (.lit 4700004)) ::
  .scalar (.store (.lit 4700000) (.lit 0)) ::
  .scalar (.store (.lit 4999) (.lit 0)) ::
  .scalar (.store (.lit 4998) (.lit 0)) ::
  .scalar (.store (.lit 4997) (.lit 0)) ::
  .scalar (.assign R.spaced (.lit 0)) ::
  .scalar (.assign R.globals (.lit 0)) ::
  .scalar (.store (.lit 524286) (.lit 1)) ::
  .scalar (.assign R.budget (.lit 131072)) ::
  .branch ⟨.load (.lit 524284), .ne, .lit 524288⟩ Label.lex.bytes ::
  .scalar (.assign R.budget (.lit 786432)) ::
  .label Label.lex.bytes :: lex

end B

def Label.cursor : Label → Cursor
  | .lex => B.lex
  | .identifier => B.identifier
  | .letter => B.letter
  | .find_child => B.find_child
  | .new_child => B.new_child
  | .child => B.child
  | .classify => B.classify
  | .type_suffix => B.type_suffix
  | .digit => B.digit
  | .level => B.level
  | .definition => B.definition
  | .theorem_kw => B.theorem_kw
  | .by_kw => B.by_kw
  | .term_kw => B.term_kw
  | .product => B.product
  | .abstraction => B.abstraction
  | .prop => B.prop
  | .type_kw => B.type_kw
  | .image_token => B.image_token
  | .source_token => B.source_token
  | .payload_token => B.payload_token
  | .quote_end => B.quote_end
  | .emit_image => B.emit_image
  | .space => B.space
  | .colon => B.colon
  | .mapsTo => B.mapsTo
  | .arrow => B.arrow
  | .punctuation => B.punctuation
  | .emit_token => B.emit_token
  | .copy_image => B.copy_image
  | .source_span => B.source_span
  | .copy_source => B.copy_source
  | .unpack => B.unpack
  | .octet => B.octet
  | .read_bit => B.read_bit
  | .next_bit => B.next_bit
  | .begin_parse => B.begin_parse
  | .action_limit => B.action_limit
  | .declaration => B.declaration
  | .header => B.header
  | .term_start => B.term_start
  | .binder => B.binder
  | .domain => B.domain
  | .atom => B.atom
  | .lookup => B.lookup
  | .globalVar => B.globalVar
  | .sort => B.sort
  | .write_atom => B.write_atom
  | .paren => B.paren
  | .paren_done => B.paren_done
  | .after_atom => B.after_atom
  | .applyApp => B.applyApp
  | .first => B.first
  | .suffix => B.suffix
  | .another => B.another
  | .anonymous => B.anonymous
  | .domain_done => B.domain_done
  | .openBinder => B.openBinder
  | .lambda_body => B.lambda_body
  | .body => B.body
  | .body_done => B.body_done
  | .wrap => B.wrap
  | .returned => B.returned
  | .def_value => B.def_value
  | .witness => B.witness
  | .witness_done => B.witness_done
  | .commit => B.commit
  | .finish => B.finish
  | .reflect => B.reflect
  | .bind_fold => B.bind_fold
  | .row_domain => B.row_domain
  | .row_arrow => B.row_arrow
  | .bind_row => B.bind_row
  | .image_row => B.image_row
  | .image_field => B.image_field
  | .bit => B.bit
  | .one => B.one
  | .digit_done => B.digit_done
  | .shift => B.shift
  | .emit_bit => B.emit_bit
  | .emit_zero => B.emit_zero
  | .apply_bit => B.apply_bit
  | .apply_row => B.apply_row
  | .wrap_image => B.wrap_image
  | .unknown => B.unknown
  | .duplicate => B.duplicate
  | .deep => B.deep
  | .invalid => B.invalid
  | .halt => B.halt

def Label.index : Label → Nat
  | .lex => 13
  | .identifier => 34
  | .letter => 38
  | .find_child => 48
  | .new_child => 53
  | .child => 61
  | .classify => 72
  | .type_suffix => 84
  | .digit => 91
  | .level => 105
  | .definition => 109
  | .theorem_kw => 112
  | .by_kw => 115
  | .term_kw => 118
  | .product => 121
  | .abstraction => 124
  | .prop => 127
  | .type_kw => 131
  | .image_token => 135
  | .source_token => 146
  | .payload_token => 156
  | .quote_end => 166
  | .emit_image => 175
  | .space => 180
  | .colon => 184
  | .mapsTo => 189
  | .arrow => 191
  | .punctuation => 194
  | .emit_token => 196
  | .copy_image => 208
  | .source_span => 218
  | .copy_source => 224
  | .unpack => 237
  | .octet => 242
  | .read_bit => 246
  | .next_bit => 251
  | .begin_parse => 260
  | .action_limit => 263
  | .declaration => 270
  | .header => 275
  | .term_start => 283
  | .binder => 289
  | .domain => 292
  | .atom => 302
  | .lookup => 309
  | .globalVar => 316
  | .sort => 321
  | .write_atom => 324
  | .paren => 332
  | .paren_done => 339
  | .after_atom => 345
  | .applyApp => 349
  | .first => 356
  | .suffix => 358
  | .another => 367
  | .anonymous => 370
  | .domain_done => 375
  | .openBinder => 378
  | .lambda_body => 395
  | .body => 397
  | .body_done => 400
  | .wrap => 408
  | .returned => 410
  | .def_value => 425
  | .witness => 427
  | .witness_done => 432
  | .commit => 435
  | .finish => 446
  | .reflect => 452
  | .bind_fold => 461
  | .row_domain => 499
  | .row_arrow => 514
  | .bind_row => 521
  | .image_row => 530
  | .image_field => 537
  | .bit => 544
  | .one => 549
  | .digit_done => 551
  | .shift => 553
  | .emit_bit => 560
  | .emit_zero => 567
  | .apply_bit => 572
  | .apply_row => 584
  | .wrap_image => 591
  | .unknown => 600
  | .duplicate => 603
  | .deep => 606
  | .invalid => 608
  | .halt => 611

set_option maxRecDepth 4096 in
/-- No assumption about a jump table. Each target occurs in the original
program with exactly this spelling and exactly this remaining code. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.TermParserGuest
