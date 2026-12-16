import FormLang.Stage2.NamedControlRun

/-!
# Resolved commands of `bootstrap/logic_source.form` (slot 12)

Each cursor is the suffix *after* a source label. Indices count source
commands, not expanded ISA rows. `LogicParserGuestSource` checks the
entire listing, including the parser after the two lexer streams.
-/
namespace FormLang.Stage2.LogicParserGuest
open NamedControl

abbrev St := NamedScalar.State 23
abbrev Cursor := List (Cmd 23)

namespace R
abbrev pc : Fin 23 := 0
abbrev tok : Fin 23 := 1
abbrev ch : Fin 23 := 2
abbrev key : Fin 23 := 3
abbrev name : Fin 23 := 4
abbrev start : Fin 23 := 5
abbrev p : Fin 23 := 6
abbrev q : Fin 23 := 7
abbrev n : Fin 23 := 8
abbrev heap : Fin 23 := 9
abbrev out : Fin 23 := 10
abbrev indices : Fin 23 := 11
abbrev variableId : Fin 23 := 12
abbrev mode : Fin 23 := 13
abbrev binder : Fin 23 := 14
abbrev stack : Fin 23 := 15
abbrev tag : Fin 23 := 16
abbrev a : Fin 23 := 17
abbrev b : Fin 23 := 18
abbrev node : Fin 23 := 19
abbrev ret : Fin 23 := 20
abbrev slot : Fin 23 := 21
abbrev bit : Fin 23 := 22
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "pc", octets% "tok", octets% "ch", octets% "key",
   octets% "name", octets% "start", octets% "p", octets% "q",
   octets% "n", octets% "heap", octets% "out", octets% "indices",
   octets% "variable", octets% "mode", octets% "binder", octets% "stack",
   octets% "tag", octets% "a", octets% "b", octets% "node",
   octets% "ret", octets% "slot", octets% "bit"]

inductive Label where
  | lex | punctuation | space | arrow | separator | identifier | letter | lookup_name | sibling
  | new_name | child | keyword | other_name | emit_name | numeral | digit | next_digit
  | number_end | emit_number | bad_number | end_text | tactic | arguments | index_argument
  | resolve_index | earlier | emit_step | begin_frame | powers | read_formula | formula | atom
  | atom_done | parenthesis | forall_binder | holds | ledger_name | next_name | list_end
  | list_start | list_pair | pair_done | unit | unit_done | ledger_done | head_done | suffix
  | conjunction | right | returned | close | quantify | connective | root | successor
  | step_done | intern | find | descend | leaf | differ | lower | same | fork | left_leaf
  | forked | allocate | list_slot | record | result | parsed | prepare | prepared | clear
  | universals | universal | instance_loop | specialize | predicate | cached | cache | resume
  | rebuild | changed | copy | next_index | advance | tables | table | table_entry | next_table
  | publish | missing_close | duplicate | bad_argument | bad_index | bad_binder | unbound
  | bad_ledger | repeated | absent | halt

def Label.bytes : Label → NamedParse.Bytes
  | .lex => octets% "lex"
  | .punctuation => octets% "punctuation"
  | .space => octets% "space"
  | .arrow => octets% "arrow"
  | .separator => octets% "separator"
  | .identifier => octets% "identifier"
  | .letter => octets% "letter"
  | .lookup_name => octets% "lookup_name"
  | .sibling => octets% "sibling"
  | .new_name => octets% "new_name"
  | .child => octets% "child"
  | .keyword => octets% "keyword"
  | .other_name => octets% "other_name"
  | .emit_name => octets% "emit_name"
  | .numeral => octets% "numeral"
  | .digit => octets% "digit"
  | .next_digit => octets% "next_digit"
  | .number_end => octets% "number_end"
  | .emit_number => octets% "emit_number"
  | .bad_number => octets% "bad_number"
  | .end_text => octets% "end_text"
  | .tactic => octets% "tactic"
  | .arguments => octets% "arguments"
  | .index_argument => octets% "index_argument"
  | .resolve_index => octets% "resolve_index"
  | .earlier => octets% "earlier"
  | .emit_step => octets% "emit_step"
  | .begin_frame => octets% "begin"
  | .powers => octets% "powers"
  | .read_formula => octets% "read_formula"
  | .formula => octets% "formula"
  | .atom => octets% "atom"
  | .atom_done => octets% "atom_done"
  | .parenthesis => octets% "parenthesis"
  | .forall_binder => octets% "forall"
  | .holds => octets% "holds"
  | .ledger_name => octets% "ledger_name"
  | .next_name => octets% "next_name"
  | .list_end => octets% "list_end"
  | .list_start => octets% "list_start"
  | .list_pair => octets% "list_pair"
  | .pair_done => octets% "pair_done"
  | .unit => octets% "unit"
  | .unit_done => octets% "unit_done"
  | .ledger_done => octets% "ledger_done"
  | .head_done => octets% "head_done"
  | .suffix => octets% "suffix"
  | .conjunction => octets% "conjunction"
  | .right => octets% "right"
  | .returned => octets% "returned"
  | .close => octets% "close"
  | .quantify => octets% "quantify"
  | .connective => octets% "connective"
  | .root => octets% "root"
  | .successor => octets% "successor"
  | .step_done => octets% "step_done"
  | .intern => octets% "intern"
  | .find => octets% "find"
  | .descend => octets% "descend"
  | .leaf => octets% "leaf"
  | .differ => octets% "differ"
  | .lower => octets% "lower"
  | .same => octets% "same"
  | .fork => octets% "fork"
  | .left_leaf => octets% "left_leaf"
  | .forked => octets% "forked"
  | .allocate => octets% "allocate"
  | .list_slot => octets% "list_slot"
  | .record => octets% "record"
  | .result => octets% "result"
  | .parsed => octets% "parsed"
  | .prepare => octets% "prepare"
  | .prepared => octets% "prepared"
  | .clear => octets% "clear"
  | .universals => octets% "universals"
  | .universal => octets% "universal"
  | .instance_loop => octets% "instance"
  | .specialize => octets% "specialize"
  | .predicate => octets% "predicate"
  | .cached => octets% "cached"
  | .cache => octets% "cache"
  | .resume => octets% "resume"
  | .rebuild => octets% "rebuild"
  | .changed => octets% "changed"
  | .copy => octets% "copy"
  | .next_index => octets% "next_index"
  | .advance => octets% "advance"
  | .tables => octets% "tables"
  | .table => octets% "table"
  | .table_entry => octets% "entry"
  | .next_table => octets% "next_table"
  | .publish => octets% "publish"
  | .missing_close => octets% "missing_close"
  | .duplicate => octets% "duplicate"
  | .bad_argument => octets% "bad_argument"
  | .bad_index => octets% "bad_index"
  | .bad_binder => octets% "bad_binder"
  | .unbound => octets% "unbound"
  | .bad_ledger => octets% "bad_ledger"
  | .repeated => octets% "repeated"
  | .absent => octets% "absent"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def absent : Cursor :=
  .scalar (.store (.lit 524286) (.lit 9)) ::
  .label Label.halt.bytes :: halt

def repeated : Cursor :=
  .scalar (.store (.lit 524286) (.lit 8)) ::
  .jump Label.halt.bytes ::
  .label Label.absent.bytes :: absent

def bad_ledger : Cursor :=
  .scalar (.store (.lit 524286) (.lit 7)) ::
  .jump Label.halt.bytes ::
  .label Label.repeated.bytes :: repeated

def unbound : Cursor :=
  .scalar (.store (.lit 524286) (.lit 6)) ::
  .jump Label.halt.bytes ::
  .label Label.bad_ledger.bytes :: bad_ledger

def bad_binder : Cursor :=
  .scalar (.store (.lit 524286) (.lit 5)) ::
  .jump Label.halt.bytes ::
  .label Label.unbound.bytes :: unbound

def bad_index : Cursor :=
  .scalar (.store (.lit 524286) (.lit 4)) ::
  .jump Label.halt.bytes ::
  .label Label.bad_binder.bytes :: bad_binder

def bad_argument : Cursor :=
  .branch ⟨.reg R.tag, .ne, .lit 7⟩ Label.halt.bytes ::
  .label Label.bad_index.bytes :: bad_index

def duplicate : Cursor :=
  .scalar (.store (.lit 524286) (.lit 3)) ::
  .jump Label.halt.bytes ::
  .label Label.bad_argument.bytes :: bad_argument

def missing_close : Cursor :=
  .scalar (.store (.lit 524286) (.lit 2)) ::
  .jump Label.halt.bytes ::
  .label Label.duplicate.bytes :: duplicate

def publish : Cursor :=
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.bin (.reg R.out) .sub (.lit 524288))) ::
  .jump Label.halt.bytes ::
  .label Label.missing_close.bytes :: missing_close

def next_table : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 3))) ::
  .jump Label.table.bytes ::
  .label Label.publish.bytes :: publish

def table_entry : Cursor :=
  .branch ⟨.reg R.n, .eq, .reg R.indices⟩ Label.next_table.bytes ::
  .branch ⟨.reg R.out, .ge, .lit 1548866⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.reg R.n)), .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 524288)) (.load (.bin (.reg R.p) .add (.reg R.n)))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .jump Label.table_entry.bytes ::
  .label Label.next_table.bytes :: next_table

def table : Cursor :=
  .branch ⟨.reg R.pc, .eq, .reg R.q⟩ Label.publish.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 524288)), .ne, .lit 3⟩ Label.next_table.bytes ::
  .scalar (.assign R.p (.load (.bin (.lit 5000000) .add (.load (.bin (.reg R.pc) .add (.lit 524289)))))) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 524289)) (.reg R.out)) ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 524290)) (.reg R.indices)) ::
  .scalar (.assign R.n (.lit 0)) ::
  .label Label.table_entry.bytes :: table_entry

def tables : Cursor :=
  .scalar (.assign R.pc (.load (.lit 5002))) ::
  .label Label.table.bytes :: table

def advance : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 3))) ::
  .jump Label.universal.bytes ::
  .label Label.tables.bytes :: tables

def next_index : Cursor :=
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .jump Label.instance_loop.bytes ::
  .label Label.advance.bytes :: advance

def copy : Cursor :=
  .branch ⟨.reg R.out, .ge, .lit 1298866⟩ Label.halt.bytes ::
  .scalar (.assign R.node (.reg R.out)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 3))) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 524288)) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 524289)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 524290)) (.reg R.b)) ::
  .jump Label.cache.bytes ::
  .label Label.next_index.bytes :: next_index

def changed : Cursor :=
  .scalar (.assign R.tag (.load (.bin (.reg R.node) .add (.lit 524288)))) ::
  .label Label.copy.bytes :: copy

def rebuild : Cursor :=
  .scalar (.assign R.b (.reg R.node)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .sub (.lit 2))) ::
  .scalar (.assign R.node (.load (.reg R.stack))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.stack) .add (.lit 1)))) ::
  .scalar (.assign R.slot (.bin (.load (.bin (.lit 5000000) .add (.reg R.node))) .add (.reg R.n))) ::
  .branch ⟨.reg R.a, .ne, .load (.bin (.reg R.node) .add (.lit 524289))⟩ Label.changed.bytes ::
  .branch ⟨.reg R.b, .eq, .load (.bin (.reg R.node) .add (.lit 524290))⟩ Label.cache.bytes ::
  .label Label.changed.bytes :: changed

def resume : Cursor :=
  .branch ⟨.reg R.stack, .eq, .lit 6000⟩ Label.next_index.bytes ::
  .branch ⟨.load (.bin (.reg R.stack) .sub (.lit 1)), .ne, .lit 0⟩ Label.rebuild.bytes ::
  .scalar (.store (.bin (.reg R.stack) .sub (.lit 1)) (.reg R.node)) ::
  .scalar (.assign R.node (.load (.bin (.lit 524290) .add (.load (.bin (.reg R.stack) .sub (.lit 2)))))) ::
  .jump Label.specialize.bytes ::
  .label Label.rebuild.bytes :: rebuild

def cache : Cursor :=
  .scalar (.store (.reg R.slot) (.reg R.node)) ::
  .label Label.resume.bytes :: resume

def cached : Cursor :=
  .scalar (.assign R.node (.load (.reg R.slot))) ::
  .jump Label.resume.bytes ::
  .label Label.cache.bytes :: cache

def predicate : Cursor :=
  .scalar (.assign R.a (.load (.bin (.reg R.node) .add (.lit 524289)))) ::
  .scalar (.assign R.b (.bin (.reg R.n) .add (.lit 1))) ::
  .jump Label.copy.bytes ::
  .label Label.cached.bytes :: cached

def specialize : Cursor :=
  .scalar (.assign R.slot (.bin (.load (.bin (.lit 5000000) .add (.reg R.node))) .add (.reg R.n))) ::
  .branch ⟨.load (.reg R.slot), .ne, .lit 0⟩ Label.cached.bytes ::
  .scalar (.assign R.tag (.load (.bin (.reg R.node) .add (.lit 524288)))) ::
  .branch ⟨.reg R.tag, .eq, .lit 0⟩ Label.cache.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 4⟩ Label.predicate.bytes ::
  .branch ⟨.reg R.tag, .gt, .lit 2⟩ Label.halt.bytes ::
  .branch ⟨.reg R.stack, .ge, .lit 9000⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.stack) (.reg R.node)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 2))) ::
  .scalar (.assign R.node (.load (.bin (.reg R.node) .add (.lit 524289)))) ::
  .jump Label.specialize.bytes ::
  .label Label.predicate.bytes :: predicate

def instance_loop : Cursor :=
  .branch ⟨.reg R.n, .eq, .reg R.indices⟩ Label.advance.bytes ::
  .scalar (.assign R.node (.load (.bin (.reg R.pc) .add (.lit 524289)))) ::
  .label Label.specialize.bytes :: specialize

def universal : Cursor :=
  .branch ⟨.reg R.pc, .eq, .reg R.q⟩ Label.tables.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 524288)), .ne, .lit 3⟩ Label.advance.bytes ::
  .scalar (.assign R.n (.lit 0)) ::
  .label Label.instance_loop.bytes :: instance_loop

def universals : Cursor :=
  .scalar (.assign R.pc (.load (.lit 5002))) ::
  .scalar (.assign R.stack (.lit 6000)) ::
  .label Label.universal.bytes :: universal

def clear : Cursor :=
  .branch ⟨.reg R.start, .eq, .reg R.p⟩ Label.universals.bytes ::
  .scalar (.store (.reg R.start) (.lit 0)) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .jump Label.clear.bytes ::
  .label Label.universals.bytes :: universals

def prepared : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 3))) ::
  .branch ⟨.reg R.pc, .lt, .reg R.q⟩ Label.prepare.bytes ::
  .scalar (.assign R.start (.lit 10000)) ::
  .label Label.clear.bytes :: clear

def prepare : Cursor :=
  .scalar (.store (.bin (.lit 5000000) .add (.reg R.pc)) (.reg R.p)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.reg R.indices))) ::
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 524288)), .ne, .lit 0⟩ Label.prepared.bytes ::
  .scalar (.store (.bin (.reg R.pc) .add (.lit 524289)) (.lit 0)) ::
  .label Label.prepared.bytes :: prepared

def parsed : Cursor :=
  .scalar (.store (.lit 1048577) (.reg R.node)) ::
  .scalar (.assign R.q (.reg R.out)) ::
  .scalar (.assign R.pc (.load (.lit 5002))) ::
  .scalar (.assign R.p (.lit 10000)) ::
  .label Label.prepare.bytes :: prepare

def result : Cursor :=
  .branch ⟨.reg R.ret, .eq, .lit 0⟩ Label.suffix.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 1⟩ Label.atom_done.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 2⟩ Label.pair_done.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 3⟩ Label.unit_done.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 4⟩ Label.ledger_done.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 5⟩ Label.head_done.bytes ::
  .branch ⟨.reg R.ret, .eq, .lit 6⟩ Label.step_done.bytes ::
  .label Label.parsed.bytes :: parsed

def record : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 524288)) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 524289)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 524290)) (.reg R.b)) ::
  .scalar (.store (.bin (.lit 5000000) .add (.reg R.node)) (.lit 0)) ::
  .scalar (.store (.reg R.slot) (.reg R.node)) ::
  .label Label.result.bytes :: result

def list_slot : Cursor :=
  .scalar (.assign R.node (.load (.lit 5003))) ::
  .branch ⟨.reg R.node, .ge, .lit 1943216⟩ Label.halt.bytes ::
  .scalar (.store (.lit 5003) (.bin (.reg R.node) .add (.lit 3))) ::
  .label Label.record.bytes :: record

def allocate : Cursor :=
  .branch ⟨.reg R.tag, .eq, .lit 5⟩ Label.list_slot.bytes ::
  .scalar (.assign R.n (.bin (.bin (.reg R.n) .add (.reg R.indices)) .add (.lit 1))) ::
  .branch ⟨.reg R.n, .gt, .lit 250000⟩ Label.halt.bytes ::
  .scalar (.assign R.node (.reg R.out)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 3))) ::
  .jump Label.record.bytes ::
  .label Label.list_slot.bytes :: list_slot

def forked : Cursor :=
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 4))) ::
  .label Label.allocate.bytes :: allocate

def left_leaf : Cursor :=
  .scalar (.store (.bin (.reg R.heap) .add (.lit 3)) (.reg R.node)) ::
  .label Label.forked.bytes :: forked

def fork : Cursor :=
  .branch ⟨.reg R.heap, .ge, .lit 11600000⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.slot) (.reg R.heap)) ::
  .scalar (.store (.reg R.heap) (.reg R.name)) ::
  .scalar (.store (.bin (.reg R.heap) .add (.lit 1)) (.reg R.bit)) ::
  .scalar (.assign R.slot (.bin (.reg R.heap) .add (.lit 2))) ::
  .branch ⟨.reg R.key, .lt, .reg R.name⟩ Label.left_leaf.bytes ::
  .scalar (.store (.bin (.reg R.heap) .add (.lit 2)) (.reg R.node)) ::
  .scalar (.assign R.slot (.bin (.reg R.heap) .add (.lit 3))) ::
  .jump Label.forked.bytes ::
  .label Label.left_leaf.bytes :: left_leaf

def same : Cursor :=
  .branch ⟨.reg R.bit, .eq, .lit 5010⟩ Label.halt.bytes ::
  .scalar (.assign R.bit (.bin (.reg R.bit) .sub (.lit 1))) ::
  .jump Label.differ.bytes ::
  .label Label.fork.bytes :: fork

def lower : Cursor :=
  .branch ⟨.reg R.ch, .ge, .reg R.name⟩ Label.find.bytes ::
  .label Label.same.bytes :: same

def differ : Cursor :=
  .scalar (.assign R.name (.bin (.reg R.q) .add (.load (.reg R.bit)))) ::
  .branch ⟨.reg R.key, .lt, .reg R.name⟩ Label.lower.bytes ::
  .branch ⟨.reg R.ch, .lt, .reg R.name⟩ Label.find.bytes ::
  .scalar (.assign R.q (.reg R.name)) ::
  .jump Label.same.bytes ::
  .label Label.lower.bytes :: lower

def leaf : Cursor :=
  .branch ⟨.reg R.bit, .ne, .lit 0⟩ Label.fork.bytes ::
  .branch ⟨.reg R.node, .eq, .lit 0⟩ Label.allocate.bytes ::
  .scalar (.assign R.ch (.load (.bin (.reg R.node) .add (.lit 524290)))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.reg R.ch))) ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.reg R.ch))) ::
  .scalar (.assign R.ch (.bin (.bin (.reg R.ch) .add (.reg R.ch)) .add (.load (.bin (.reg R.node) .add (.lit 524288))))) ::
  .branch ⟨.reg R.key, .eq, .reg R.ch⟩ Label.result.bytes ::
  .scalar (.assign R.bit (.lit 5033)) ::
  .scalar (.assign R.q (.lit 0)) ::
  .label Label.differ.bytes :: differ

def descend : Cursor :=
  .scalar (.assign R.node (.load (.reg R.slot))) ::
  .branch ⟨.reg R.node, .lt, .lit 10000000⟩ Label.leaf.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 1)), .lt, .reg R.bit⟩ Label.fork.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.node) .add (.lit 2))) ::
  .branch ⟨.reg R.key, .lt, .load (.reg R.node)⟩ Label.descend.bytes ::
  .scalar (.assign R.slot (.bin (.reg R.node) .add (.lit 3))) ::
  .jump Label.descend.bytes ::
  .label Label.leaf.bytes :: leaf

def find : Cursor :=
  .scalar (.assign R.slot (.bin (.lit 5000000) .add (.reg R.a))) ::
  .label Label.descend.bytes :: descend

def intern : Cursor :=
  .scalar (.assign R.key (.bin (.reg R.b) .add (.reg R.b))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.bin (.reg R.key) .add (.reg R.key)) .add (.reg R.tag))) ::
  .scalar (.assign R.bit (.lit 0)) ::
  .label Label.find.bytes :: find

def step_done : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.a (.load (.lit 5006))) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .scalar (.assign R.ret (.lit 7)) ::
  .jump Label.intern.bytes ::
  .label Label.intern.bytes :: intern

def successor : Cursor :=
  .scalar (.assign R.tag (.lit 1)) ::
  .scalar (.assign R.a (.load (.lit 5005))) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .scalar (.assign R.ret (.lit 6)) ::
  .jump Label.intern.bytes ::
  .label Label.step_done.bytes :: step_done

def root : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.variableId, .eq, .lit 0⟩ Label.parsed.bytes ::
  .branch ⟨.load (.lit 5004), .eq, .lit 0⟩ Label.absent.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 2⟩ Label.successor.bytes ::
  .scalar (.store (.bin (.lit 5005) .add (.reg R.mode)) (.reg R.node)) ::
  .scalar (.assign R.mode (.bin (.reg R.mode) .add (.lit 1))) ::
  .jump Label.read_formula.bytes ::
  .label Label.successor.bytes :: successor

def connective : Cursor :=
  .scalar (.assign R.ret (.lit 0)) ::
  .jump Label.intern.bytes ::
  .label Label.root.bytes :: root

def quantify : Cursor :=
  .scalar (.assign R.binder (.lit 0)) ::
  .scalar (.assign R.a (.reg R.node)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .label Label.connective.bytes :: connective

def close : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 41⟩ Label.missing_close.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.suffix.bytes ::
  .label Label.quantify.bytes :: quantify

def returned : Cursor :=
  .scalar (.assign R.tag (.load (.reg R.stack))) ::
  .branch ⟨.reg R.tag, .eq, .lit 0⟩ Label.root.bytes ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .sub (.lit 2))) ::
  .branch ⟨.reg R.tag, .eq, .lit 4⟩ Label.close.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 3⟩ Label.quantify.bytes ::
  .scalar (.assign R.a (.load (.bin (.reg R.stack) .add (.lit 3)))) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .jump Label.connective.bytes ::
  .label Label.close.bytes :: close

def right : Cursor :=
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 2))) ::
  .scalar (.store (.reg R.stack) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.stack) .add (.lit 1)) (.reg R.node)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.formula.bytes ::
  .label Label.returned.bytes :: returned

def conjunction : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .label Label.right.bytes :: right

def suffix : Cursor :=
  .branch ⟨.load (.reg R.tok), .eq, .lit 38⟩ Label.conjunction.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 45⟩ Label.returned.bytes ::
  .branch ⟨.load (.reg R.stack), .eq, .lit 2⟩ Label.returned.bytes ::
  .scalar (.assign R.tag (.lit 1)) ::
  .jump Label.right.bytes ::
  .label Label.conjunction.bytes :: conjunction

def head_done : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.a (.reg R.node)) ::
  .scalar (.assign R.b (.reg R.p)) ::
  .jump Label.connective.bytes ::
  .label Label.suffix.bytes :: suffix

def ledger_done : Cursor :=
  .branch ⟨.reg R.mode, .ne, .lit 2⟩ Label.suffix.bytes ::
  .branch ⟨.load (.reg R.start), .ne, .reg R.variableId⟩ Label.suffix.bytes ::
  .scalar (.assign R.p (.reg R.node)) ::
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.lit 2)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.assign R.ret (.lit 5)) ::
  .jump Label.intern.bytes ::
  .label Label.head_done.bytes :: head_done

def unit_done : Cursor :=
  .scalar (.assign R.tag (.lit 1)) ::
  .scalar (.assign R.a (.reg R.node)) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .jump Label.connective.bytes ::
  .label Label.ledger_done.bytes :: ledger_done

def unit : Cursor :=
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.lit 1)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.assign R.ret (.lit 3)) ::
  .jump Label.intern.bytes ::
  .label Label.unit_done.bytes :: unit_done

def pair_done : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 2))) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .branch ⟨.reg R.p, .ge, .reg R.start⟩ Label.list_pair.bytes ::
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.reg R.node)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.assign R.ret (.lit 4)) ::
  .jump Label.intern.bytes ::
  .label Label.unit.bytes :: unit

def list_pair : Cursor :=
  .scalar (.assign R.tag (.lit 5)) ::
  .scalar (.assign R.a (.load (.reg R.p))) ::
  .scalar (.assign R.ret (.lit 2)) ::
  .jump Label.intern.bytes ::
  .label Label.pair_done.bytes :: pair_done

def list_start : Cursor :=
  .branch ⟨.reg R.p, .lt, .reg R.start⟩ Label.unit.bytes ::
  .scalar (.assign R.b (.lit 0)) ::
  .label Label.list_pair.bytes :: list_pair

def list_end : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 93⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.tok) .sub (.lit 1))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .branch ⟨.reg R.mode, .ne, .lit 1⟩ Label.list_start.bytes ::
  .branch ⟨.load (.reg R.start), .ne, .reg R.variableId⟩ Label.list_start.bytes ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 2))) ::
  .label Label.list_start.bytes :: list_start

def next_name : Cursor :=
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 44⟩ Label.list_end.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.ledger_name.bytes ::
  .label Label.list_end.bytes :: list_end

def ledger_name : Cursor :=
  .branch ⟨.load (.reg R.tok), .lt, .lit 3000000⟩ Label.bad_ledger.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .reg R.variableId⟩ Label.next_name.bytes ::
  .branch ⟨.reg R.tok, .ne, .reg R.start⟩ Label.repeated.bytes ::
  .scalar (.store (.lit 5004) (.lit 1)) ::
  .label Label.next_name.bytes :: next_name

def holds : Cursor :=
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .scalar (.assign R.start (.reg R.tok)) ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 93⟩ Label.list_end.bytes ::
  .label Label.ledger_name.bytes :: ledger_name

def forall_binder : Cursor :=
  .branch ⟨.reg R.binder, .ne, .lit 0⟩ Label.bad_binder.bytes ::
  .scalar (.assign R.binder (.load (.reg R.tok))) ::
  .branch ⟨.reg R.binder, .lt, .lit 3000000⟩ Label.bad_binder.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 1)), .ne, .lit 46⟩ Label.halt.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 2))) ::
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 2))) ::
  .scalar (.store (.reg R.stack) (.lit 3)) ::
  .jump Label.formula.bytes ::
  .label Label.holds.bytes :: holds

def parenthesis : Cursor :=
  .scalar (.assign R.stack (.bin (.reg R.stack) .add (.lit 2))) ::
  .scalar (.store (.reg R.stack) (.lit 4)) ::
  .jump Label.formula.bytes ::
  .label Label.forall_binder.bytes :: forall_binder

def atom_done : Cursor :=
  .branch ⟨.load (.reg R.tok), .ne, .lit 91⟩ Label.suffix.bytes ::
  .branch ⟨.reg R.binder, .eq, .lit 0⟩ Label.unbound.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 1)), .ne, .reg R.binder⟩ Label.unbound.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 2)), .ne, .lit 93⟩ Label.unbound.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .scalar (.assign R.tag (.lit 4)) ::
  .scalar (.assign R.a (.reg R.node)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .jump Label.connective.bytes ::
  .label Label.parenthesis.bytes :: parenthesis

def atom : Cursor :=
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.reg R.name)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.assign R.ret (.lit 1)) ::
  .jump Label.intern.bytes ::
  .label Label.atom_done.bytes :: atom_done

def formula : Cursor :=
  .branch ⟨.reg R.stack, .gt, .lit 6256⟩ Label.halt.bytes ::
  .scalar (.assign R.name (.load (.reg R.tok))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .branch ⟨.reg R.name, .eq, .lit 40⟩ Label.parenthesis.bytes ::
  .branch ⟨.reg R.name, .lt, .lit 3000000⟩ Label.halt.bytes ::
  .scalar (.assign R.key (.load (.bin (.reg R.name) .add (.lit 3)))) ::
  .branch ⟨.reg R.key, .eq, .lit 3534730327660⟩ Label.forall_binder.bytes ::
  .branch ⟨.reg R.key, .ne, .lit 19561919091⟩ Label.atom.bytes ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 91⟩ Label.holds.bytes ::
  .label Label.atom.bytes :: atom

def read_formula : Cursor :=
  .scalar (.assign R.tok (.lit 2600000)) ::
  .scalar (.assign R.binder (.lit 0)) ::
  .scalar (.assign R.stack (.lit 6000)) ::
  .scalar (.store (.reg R.stack) (.lit 0)) ::
  .label Label.formula.bytes :: formula

def powers : Cursor :=
  .scalar (.store (.reg R.bit) (.bin (.load (.bin (.reg R.bit) .sub (.lit 1))) .add (.load (.bin (.reg R.bit) .sub (.lit 1))))) ::
  .scalar (.assign R.bit (.bin (.reg R.bit) .add (.lit 1))) ::
  .branch ⟨.reg R.bit, .le, .lit 5033⟩ Label.powers.bytes ::
  .scalar (.assign R.heap (.lit 10000000)) ::
  .scalar (.assign R.n (.lit 0)) ::
  .scalar (.assign R.mode (.lit 0)) ::
  .label Label.read_formula.bytes :: read_formula

def begin_frame : Cursor :=
  .scalar (.store (.lit 1048576) (.reg R.n)) ::
  .scalar (.store (.lit 5002) (.reg R.out)) ::
  .scalar (.store (.lit 5003) (.lit 1550000)) ::
  .scalar (.store (.lit 5004) (.lit 0)) ::
  .scalar (.store (.lit 5000001) (.lit 0)) ::
  .scalar (.store (.lit 5000002) (.lit 0)) ::
  .scalar (.store (.lit 5010) (.lit 1)) ::
  .scalar (.assign R.bit (.lit 5011)) ::
  .label Label.powers.bytes :: powers

def emit_step : Cursor :=
  .scalar (.store (.bin (.reg R.out) .add (.lit 524288)) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 524289)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 524290)) (.reg R.b)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 3))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 0⟩ Label.begin_frame.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 59⟩ Label.halt.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.tactic.bytes ::
  .label Label.begin_frame.bytes :: begin_frame

def earlier : Cursor :=
  .branch ⟨.reg R.b, .eq, .lit 0⟩ Label.bad_index.bytes ::
  .label Label.emit_step.bytes :: emit_step

def resolve_index : Cursor :=
  .scalar (.assign R.b (.load (.bin (.reg R.name) .add (.lit 4)))) ::
  .branch ⟨.reg R.tag, .eq, .lit 7⟩ Label.earlier.bytes ::
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.duplicate.bytes ::
  .scalar (.assign R.indices (.bin (.reg R.indices) .add (.lit 1))) ::
  .scalar (.assign R.b (.reg R.indices)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 4)) (.reg R.b)) ::
  .jump Label.emit_step.bytes ::
  .label Label.earlier.bytes :: earlier

def index_argument : Cursor :=
  .scalar (.assign R.name (.load (.reg R.tok))) ::
  .branch ⟨.reg R.name, .lt, .lit 3000000⟩ Label.bad_index.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .branch ⟨.load (.reg R.tok), .eq, .lit 59⟩ Label.resolve_index.bytes ::
  .branch ⟨.load (.reg R.tok), .ne, .lit 0⟩ Label.bad_index.bytes ::
  .label Label.resolve_index.bytes :: resolve_index

def arguments : Cursor :=
  .scalar (.assign R.a (.lit 0)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .branch ⟨.reg R.tag, .lt, .lit 2⟩ Label.emit_step.bytes ::
  .branch ⟨.reg R.tag, .eq, .lit 6⟩ Label.index_argument.bytes ::
  .branch ⟨.load (.reg R.tok), .lt, .lit 128⟩ Label.bad_argument.bytes ::
  .branch ⟨.load (.reg R.tok), .ge, .lit 3000000⟩ Label.bad_argument.bytes ::
  .scalar (.assign R.a (.bin (.load (.reg R.tok)) .sub (.lit 128))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .branch ⟨.reg R.tag, .eq, .lit 7⟩ Label.index_argument.bytes ::
  .branch ⟨.reg R.tag, .ne, .lit 5⟩ Label.emit_step.bytes ::
  .branch ⟨.load (.reg R.tok), .lt, .lit 128⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.tok), .ge, .lit 3000000⟩ Label.halt.bytes ::
  .scalar (.assign R.b (.bin (.load (.reg R.tok)) .sub (.lit 128))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.emit_step.bytes ::
  .label Label.index_argument.bytes :: index_argument

def tactic : Cursor :=
  .branch ⟨.reg R.n, .ge, .lit 8192⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.tok), .lt, .lit 3000000⟩ Label.halt.bytes ::
  .scalar (.assign R.key (.load (.bin (.load (.reg R.tok)) .add (.lit 3)))) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .scalar (.assign R.tag (.lit 0)) ::
  .branch ⟨.reg R.key, .eq, .lit 28418324847⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 1)) ::
  .branch ⟨.reg R.key, .eq, .lit 31106741492⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 2)) ::
  .branch ⟨.reg R.key, .eq, .lit 27365241332⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 3)) ::
  .branch ⟨.reg R.key, .eq, .lit 26274969209⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 4)) ::
  .branch ⟨.reg R.key, .eq, .lit 26780431091⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 5)) ::
  .branch ⟨.reg R.key, .eq, .lit 14064⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 6)) ::
  .branch ⟨.reg R.key, .eq, .lit 1⟩ Label.arguments.bytes ::
  .scalar (.assign R.tag (.lit 7)) ::
  .branch ⟨.reg R.key, .ne, .lit 12532⟩ Label.halt.bytes ::
  .label Label.arguments.bytes :: arguments

def end_text : Cursor :=
  .scalar (.store (.reg R.tok) (.lit 0)) ::
  .scalar (.assign R.tok (.load (.lit 5001))) ::
  .branch ⟨.reg R.tok, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.out (.lit 524290)) ::
  .scalar (.assign R.indices (.lit 0)) ::
  .scalar (.assign R.variableId (.lit 0)) ::
  .scalar (.assign R.n (.lit 0)) ::
  .branch ⟨.load (.reg R.tok), .lt, .lit 3000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.load (.reg R.tok)) .add (.lit 3)), .ne, .lit 7628415720419391470⟩ Label.tactic.bytes ::
  .scalar (.assign R.variableId (.load (.bin (.reg R.tok) .add (.lit 1)))) ::
  .branch ⟨.reg R.variableId, .lt, .lit 3000000⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.tok) .add (.lit 2)), .ne, .lit 59⟩ Label.halt.bytes ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 3))) ::
  .label Label.tactic.bytes :: tactic

def bad_number : Cursor :=
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.lex.bytes ::
  .label Label.end_text.bytes :: end_text

def emit_number : Cursor :=
  .scalar (.store (.reg R.tok) (.bin (.reg R.n) .add (.lit 128))) ::
  .label Label.bad_number.bytes :: bad_number

def number_end : Cursor :=
  .scalar (.store (.reg R.tok) (.lit 127)) ::
  .branch ⟨.reg R.pc, .gt, .bin (.reg R.start) .add (.lit 5)⟩ Label.bad_number.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 59⟩ Label.emit_number.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 32⟩ Label.bad_number.bytes ::
  .label Label.emit_number.bytes :: emit_number

def next_digit : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.number_end.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.digit.bytes ::
  .label Label.number_end.bytes :: number_end

def digit : Cursor :=
  .branch ⟨.reg R.pc, .ge, .lit 786432⟩ Label.halt.bytes ::
  .branch ⟨.reg R.pc, .ge, .bin (.reg R.start) .add (.lit 5)⟩ Label.next_digit.bytes ::
  .scalar (.assign R.p (.bin (.reg R.n) .add (.reg R.n))) ::
  .scalar (.assign R.q (.bin (.reg R.p) .add (.reg R.p))) ::
  .scalar (.assign R.n (.bin (.bin (.bin (.bin (.reg R.q) .add (.reg R.q)) .add (.reg R.p)) .add (.reg R.ch)) .sub (.lit 48))) ::
  .label Label.next_digit.bytes :: next_digit

def numeral : Cursor :=
  .scalar (.assign R.start (.reg R.pc)) ::
  .scalar (.assign R.n (.lit 0)) ::
  .label Label.digit.bytes :: digit

def emit_name : Cursor :=
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.reg R.key)) ::
  .scalar (.store (.bin (.lit 5000000) .add (.reg R.name)) (.lit 0)) ::
  .scalar (.store (.reg R.tok) (.reg R.name)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .jump Label.lex.bytes ::
  .label Label.numeral.bytes :: numeral

def other_name : Cursor :=
  .scalar (.assign R.key (.lit 0)) ::
  .label Label.emit_name.bytes :: emit_name

def keyword : Cursor :=
  .branch ⟨.reg R.pc, .le, .bin (.reg R.start) .add (.lit 9)⟩ Label.emit_name.bytes ::
  .branch ⟨.reg R.pc, .ne, .bin (.reg R.start) .add (.lit 10)⟩ Label.other_name.bytes ::
  .branch ⟨.reg R.key, .ne, .lit 7479277417458775290⟩ Label.other_name.bytes ::
  .branch ⟨.load (.bin (.reg R.pc) .sub (.lit 1)), .ne, .lit 101⟩ Label.other_name.bytes ::
  .scalar (.assign R.key (.lit 1)) ::
  .jump Label.emit_name.bytes ::
  .label Label.other_name.bytes :: other_name

def child : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.name) .add (.lit 2))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.keyword.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.keyword.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.letter.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.keyword.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 122⟩ Label.letter.bytes ::
  .label Label.keyword.bytes :: keyword

def new_name : Cursor :=
  .scalar (.assign R.name (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 5))) ::
  .scalar (.store (.reg R.p) (.reg R.name)) ::
  .scalar (.store (.reg R.name) (.reg R.ch)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 4)) (.lit 0)) ::
  .label Label.child.bytes :: child

def sibling : Cursor :=
  .branch ⟨.reg R.name, .eq, .lit 0⟩ Label.new_name.bytes ::
  .branch ⟨.load (.reg R.name), .eq, .reg R.ch⟩ Label.child.bytes ::
  .scalar (.assign R.p (.bin (.reg R.name) .add (.lit 1))) ::
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .jump Label.sibling.bytes ::
  .label Label.new_name.bytes :: new_name

def lookup_name : Cursor :=
  .scalar (.assign R.name (.load (.reg R.p))) ::
  .label Label.sibling.bytes :: sibling

def letter : Cursor :=
  .branch ⟨.reg R.pc, .ge, .lit 786432⟩ Label.halt.bytes ::
  .branch ⟨.reg R.pc, .ge, .bin (.reg R.start) .add (.lit 9)⟩ Label.lookup_name.bytes ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.bin (.reg R.key) .add (.reg R.key)) .add (.reg R.ch))) ::
  .label Label.lookup_name.bytes :: lookup_name

def identifier : Cursor :=
  .scalar (.assign R.start (.reg R.pc)) ::
  .scalar (.assign R.key (.lit 0)) ::
  .scalar (.assign R.p (.lit 5000)) ::
  .label Label.letter.bytes :: letter

def separator : Cursor :=
  .branch ⟨.load (.lit 5001), .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.store (.lit 5001) (.bin (.reg R.tok) .add (.lit 1))) ::
  .scalar (.assign R.ch (.lit 0)) ::
  .jump Label.punctuation.bytes ::
  .label Label.identifier.bytes :: identifier

def arrow : Cursor :=
  .branch ⟨.load (.bin (.reg R.pc) .add (.lit 1)), .ne, .lit 62⟩ Label.halt.bytes ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .jump Label.punctuation.bytes ::
  .label Label.separator.bytes :: separator

def space : Cursor :=
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .jump Label.lex.bytes ::
  .label Label.arrow.bytes :: arrow

def punctuation : Cursor :=
  .scalar (.store (.reg R.tok) (.reg R.ch)) ::
  .scalar (.assign R.tok (.bin (.reg R.tok) .add (.lit 1))) ::
  .label Label.space.bytes :: space

def lex : Cursor :=
  .branch ⟨.reg R.pc, .gt, .lit 786432⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.pc))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.end_text.bytes ::
  .branch ⟨.reg R.pc, .eq, .lit 786432⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.separator.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.space.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 13⟩ Label.space.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 127⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 45⟩ Label.arrow.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.identifier.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.numeral.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.identifier.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.punctuation.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 122⟩ Label.identifier.bytes ::
  .label Label.punctuation.bytes :: punctuation

def entry : Cursor :=
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.store (.lit 524286) (.lit 1)) ::
  .scalar (.assign R.pc (.lit 524288)) ::
  .scalar (.assign R.tok (.lit 2600000)) ::
  .scalar (.assign R.heap (.lit 3000000)) ::
  .scalar (.store (.lit 5000) (.lit 0)) ::
  .scalar (.store (.lit 5001) (.lit 0)) ::
  .label Label.lex.bytes :: lex

end B

def Label.cursor : Label → Cursor
  | .lex => B.lex
  | .punctuation => B.punctuation
  | .space => B.space
  | .arrow => B.arrow
  | .separator => B.separator
  | .identifier => B.identifier
  | .letter => B.letter
  | .lookup_name => B.lookup_name
  | .sibling => B.sibling
  | .new_name => B.new_name
  | .child => B.child
  | .keyword => B.keyword
  | .other_name => B.other_name
  | .emit_name => B.emit_name
  | .numeral => B.numeral
  | .digit => B.digit
  | .next_digit => B.next_digit
  | .number_end => B.number_end
  | .emit_number => B.emit_number
  | .bad_number => B.bad_number
  | .end_text => B.end_text
  | .tactic => B.tactic
  | .arguments => B.arguments
  | .index_argument => B.index_argument
  | .resolve_index => B.resolve_index
  | .earlier => B.earlier
  | .emit_step => B.emit_step
  | .begin_frame => B.begin_frame
  | .powers => B.powers
  | .read_formula => B.read_formula
  | .formula => B.formula
  | .atom => B.atom
  | .atom_done => B.atom_done
  | .parenthesis => B.parenthesis
  | .forall_binder => B.forall_binder
  | .holds => B.holds
  | .ledger_name => B.ledger_name
  | .next_name => B.next_name
  | .list_end => B.list_end
  | .list_start => B.list_start
  | .list_pair => B.list_pair
  | .pair_done => B.pair_done
  | .unit => B.unit
  | .unit_done => B.unit_done
  | .ledger_done => B.ledger_done
  | .head_done => B.head_done
  | .suffix => B.suffix
  | .conjunction => B.conjunction
  | .right => B.right
  | .returned => B.returned
  | .close => B.close
  | .quantify => B.quantify
  | .connective => B.connective
  | .root => B.root
  | .successor => B.successor
  | .step_done => B.step_done
  | .intern => B.intern
  | .find => B.find
  | .descend => B.descend
  | .leaf => B.leaf
  | .differ => B.differ
  | .lower => B.lower
  | .same => B.same
  | .fork => B.fork
  | .left_leaf => B.left_leaf
  | .forked => B.forked
  | .allocate => B.allocate
  | .list_slot => B.list_slot
  | .record => B.record
  | .result => B.result
  | .parsed => B.parsed
  | .prepare => B.prepare
  | .prepared => B.prepared
  | .clear => B.clear
  | .universals => B.universals
  | .universal => B.universal
  | .instance_loop => B.instance_loop
  | .specialize => B.specialize
  | .predicate => B.predicate
  | .cached => B.cached
  | .cache => B.cache
  | .resume => B.resume
  | .rebuild => B.rebuild
  | .changed => B.changed
  | .copy => B.copy
  | .next_index => B.next_index
  | .advance => B.advance
  | .tables => B.tables
  | .table => B.table
  | .table_entry => B.table_entry
  | .next_table => B.next_table
  | .publish => B.publish
  | .missing_close => B.missing_close
  | .duplicate => B.duplicate
  | .bad_argument => B.bad_argument
  | .bad_index => B.bad_index
  | .bad_binder => B.bad_binder
  | .unbound => B.unbound
  | .bad_ledger => B.bad_ledger
  | .repeated => B.repeated
  | .absent => B.absent
  | .halt => B.halt

def Label.index : Label → Nat
  | .lex => 7
  | .punctuation => 25
  | .space => 28
  | .arrow => 31
  | .separator => 35
  | .identifier => 40
  | .letter => 44
  | .lookup_name => 54
  | .sibling => 56
  | .new_name => 62
  | .child => 70
  | .keyword => 81
  | .other_name => 88
  | .emit_name => 90
  | .numeral => 96
  | .digit => 99
  | .next_digit => 105
  | .number_end => 110
  | .emit_number => 115
  | .bad_number => 117
  | .end_text => 120
  | .tactic => 134
  | .arguments => 155
  | .index_argument => 171
  | .resolve_index => 177
  | .earlier => 185
  | .emit_step => 187
  | .begin_frame => 197
  | .powers => 206
  | .read_formula => 213
  | .formula => 218
  | .atom => 228
  | .atom_done => 234
  | .parenthesis => 244
  | .forall_binder => 248
  | .holds => 257
  | .ledger_name => 261
  | .next_name => 266
  | .list_end => 271
  | .list_start => 278
  | .list_pair => 281
  | .pair_done => 286
  | .unit => 295
  | .unit_done => 301
  | .ledger_done => 306
  | .head_done => 315
  | .suffix => 320
  | .conjunction => 326
  | .right => 328
  | .returned => 334
  | .close => 343
  | .quantify => 347
  | .connective => 351
  | .root => 354
  | .successor => 362
  | .step_done => 368
  | .intern => 374
  | .find => 379
  | .descend => 381
  | .leaf => 389
  | .differ => 399
  | .lower => 405
  | .same => 407
  | .fork => 411
  | .left_leaf => 421
  | .forked => 423
  | .allocate => 425
  | .list_slot => 432
  | .record => 436
  | .result => 442
  | .parsed => 450
  | .prepare => 455
  | .prepared => 460
  | .clear => 464
  | .universals => 469
  | .universal => 472
  | .instance_loop => 476
  | .specialize => 479
  | .predicate => 492
  | .cached => 496
  | .cache => 499
  | .resume => 501
  | .rebuild => 507
  | .changed => 515
  | .copy => 517
  | .next_index => 525
  | .advance => 528
  | .tables => 531
  | .table => 533
  | .table_entry => 540
  | .next_table => 548
  | .publish => 551
  | .missing_close => 555
  | .duplicate => 558
  | .bad_argument => 561
  | .bad_index => 563
  | .bad_binder => 566
  | .unbound => 569
  | .bad_ledger => 572
  | .repeated => 575
  | .absent => 578
  | .halt => 580

set_option maxRecDepth 4096 in
/-- Every declared jump target is an actual suffix in the same program. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have suffix : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← suffix, List.take_append_drop]

end FormLang.Stage2.LogicParserGuest
