import FormLang.Stage2.NamedControlRun

/-!
# Resolved control flow of `bootstrap/imports.form`

Cursors are actual suffixes of the slot 9 program. Register numbers follow
its single declaration. Label indices count source commands, not ISA rows.
`ImportsGuestSource` checks the entire listing against the shipped file.
-/
namespace FormLang.Stage2.ImportsGuest
open NamedControl

abbrev St := NamedScalar.State 19
abbrev Code := List (Cmd 19)
abbrev Cursor := Code

namespace R
abbrev p : Fin 19 := 0
abbrev ch : Fin 19 := 1
abbrev start : Fin 19 := 2
abbrev stop : Fin 19 := 3
abbrev mode : Fin 19 := 4
abbrev node : Fin 19 := 5
abbrev link : Fin 19 := 6
abbrev heap : Fin 19 := 7
abbrev raw : Fin 19 := 8
abbrev root : Fin 19 := 9
abbrev out : Fin 19 := 10
abbrev requests : Fin 19 := 11
abbrev sp : Fin 19 := 12
abbrev line : Fin 19 := 13
abbrev split : Fin 19 := 14
abbrev pending : Fin 19 := 15
abbrev kind : Fin 19 := 16
abbrev limit : Fin 19 := 17
abbrev budget : Fin 19 := 18
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "p", octets% "ch", octets% "start", octets% "stop",
   octets% "mode", octets% "node", octets% "link", octets% "heap",
   octets% "raw", octets% "root", octets% "out", octets% "requests",
   octets% "sp", octets% "line", octets% "split", octets% "pending",
   octets% "kind", octets% "limit", octets% "budget"]

inductive Label where
  | init | stem | intern | letter | accepted | sibling | allocate
  | matched | indexed_name | source | span | next_file | sys | opcode
  | sys_end | copy_sys | resolve | visit | begin_file | next_line | scan
  | content | extend | space | comment | classify | keyword | skip
  | name | lookup | missing | request | definition | theorem_kw | proof
  | localLine | join | first | newline | boundary | separator | copy
  | copy_line | done | resume | finish | success | batch | copy_request
  | publish | bad_name | bad_import | cycle | deep | halt

def Label.bytes : Label → NamedParse.Bytes
  | .init => octets% "init"
  | .stem => octets% "stem"
  | .intern => octets% "intern"
  | .letter => octets% "letter"
  | .accepted => octets% "accepted"
  | .sibling => octets% "sibling"
  | .allocate => octets% "allocate"
  | .matched => octets% "matched"
  | .indexed_name => octets% "indexed_name"
  | .source => octets% "source"
  | .span => octets% "span"
  | .next_file => octets% "next_file"
  | .sys => octets% "sys"
  | .opcode => octets% "opcode"
  | .sys_end => octets% "sys_end"
  | .copy_sys => octets% "copy_sys"
  | .resolve => octets% "resolve"
  | .visit => octets% "visit"
  | .begin_file => octets% "begin_file"
  | .next_line => octets% "next_line"
  | .scan => octets% "scan"
  | .content => octets% "content"
  | .extend => octets% "extend"
  | .space => octets% "space"
  | .comment => octets% "comment"
  | .classify => octets% "classify"
  | .keyword => octets% "keyword"
  | .skip => octets% "skip"
  | .name => octets% "name"
  | .lookup => octets% "lookup"
  | .missing => octets% "missing"
  | .request => octets% "request"
  | .definition => octets% "definition"
  | .theorem_kw => octets% "theorem_kw"
  | .proof => octets% "proof"
  | .localLine => octets% "local"
  | .join => octets% "join"
  | .first => octets% "first"
  | .newline => octets% "newline"
  | .boundary => octets% "boundary"
  | .separator => octets% "separator"
  | .copy => octets% "copy"
  | .copy_line => octets% "copy_line"
  | .done => octets% "done"
  | .resume => octets% "resume"
  | .finish => octets% "finish"
  | .success => octets% "success"
  | .batch => octets% "batch"
  | .copy_request => octets% "copy_request"
  | .publish => octets% "publish"
  | .bad_name => octets% "bad_name"
  | .bad_import => octets% "bad_import"
  | .cycle => octets% "cycle"
  | .deep => octets% "deep"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def deep : Cursor :=
  .branch ⟨.reg R.requests, .ne, .lit 1850000⟩ Label.batch.bytes ::
  .scalar (.store (.lit 524286) (.lit 4)) ::
  .label Label.halt.bytes :: halt

def cycle : Cursor :=
  .scalar (.store (.lit 524286) (.lit 3)) ::
  .jump Label.halt.bytes ::
  .label Label.deep.bytes :: deep

def bad_import : Cursor :=
  .scalar (.store (.lit 524286) (.lit 2)) ::
  .jump Label.halt.bytes ::
  .label Label.cycle.bytes :: cycle

def bad_name : Cursor :=
  .branch ⟨.reg R.mode, .ne, .lit 2⟩ Label.halt.bytes ::
  .label Label.bad_import.bytes :: bad_import

def publish : Cursor :=
  .scalar (.store (.lit 524287) (.bin (.reg R.out) .sub (.lit 1048576))) ::
  .jump Label.halt.bytes ::
  .label Label.bad_name.bytes :: bad_name

def copy_request : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.requests⟩ Label.copy_request.bytes ::
  .scalar (.store (.lit 524286) (.lit 1)) ::
  .label Label.publish.bytes :: publish

def batch : Cursor :=
  .scalar (.assign R.out (.lit 1048576)) ::
  .scalar (.assign R.p (.lit 1850000)) ::
  .label Label.copy_request.bytes :: copy_request

def success : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .jump Label.publish.bytes ::
  .label Label.batch.bytes :: batch

def finish : Cursor :=
  .branch ⟨.reg R.requests, .ne, .lit 1850000⟩ Label.batch.bytes ::
  .branch ⟨.reg R.pending, .ne, .lit 0⟩ Label.success.bytes ::
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.success.bytes :: success

def resume : Cursor :=
  .scalar (.assign R.p (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .jump Label.begin_file.bytes ::
  .label Label.finish.bytes :: finish

def done : Cursor :=
  .scalar (.assign R.node (.load (.reg R.sp))) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 2)) ::
  .branch ⟨.reg R.sp, .eq, .lit 5002⟩ Label.finish.bytes ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .sub (.lit 2))) ::
  .label Label.resume.bytes :: resume

def copy_line : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.start))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .branch ⟨.reg R.start, .lt, .reg R.stop⟩ Label.copy_line.bytes ::
  .jump Label.next_line.bytes ::
  .label Label.done.bytes :: done

def copy : Cursor :=
  .scalar (.assign R.pending (.reg R.kind)) ::
  .label Label.copy_line.bytes :: copy_line

def separator : Cursor :=
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.copy.bytes :: copy

def boundary : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .label Label.separator.bytes :: separator

def newline : Cursor :=
  .scalar (.store (.reg R.out) (.lit 10)) ::
  .jump Label.separator.bytes ::
  .label Label.boundary.bytes :: boundary

def first : Cursor :=
  .branch ⟨.reg R.sp, .eq, .lit 5002⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.out, .eq, .lit 1048576⟩ Label.copy.bytes ::
  .label Label.newline.bytes :: newline

def join : Cursor :=
  .scalar (.assign R.kind (.lit 2)) ::
  .scalar (.store (.reg R.out) (.lit 32)) ::
  .jump Label.separator.bytes ::
  .label Label.first.bytes :: first

def localLine : Cursor :=
  .branch ⟨.reg R.pending, .eq, .lit 0⟩ Label.first.bytes ::
  .branch ⟨.reg R.pending, .ne, .lit 2⟩ Label.newline.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 2⟩ Label.newline.bytes ::
  .branch ⟨.load (.reg R.line), .eq, .lit 32⟩ Label.join.bytes ::
  .branch ⟨.load (.reg R.line), .ne, .lit 9⟩ Label.newline.bytes ::
  .label Label.join.bytes :: join

def proof : Cursor :=
  .scalar (.assign R.kind (.lit 2)) ::
  .label Label.localLine.bytes :: localLine

def theorem_kw : Cursor :=
  .branch ⟨.load (.reg R.start), .ne, .lit 116⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 1)), .ne, .lit 104⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 2)), .ne, .lit 101⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 3)), .ne, .lit 111⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 4)), .ne, .lit 114⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 5)), .ne, .lit 101⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 6)), .ne, .lit 109⟩ Label.localLine.bytes ::
  .label Label.proof.bytes :: proof

def definition : Cursor :=
  .branch ⟨.load (.reg R.start), .ne, .lit 100⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 1)), .ne, .lit 101⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 2)), .ne, .lit 102⟩ Label.localLine.bytes ::
  .jump Label.proof.bytes ::
  .label Label.theorem_kw.bytes :: theorem_kw

def request : Cursor :=
  .scalar (.store (.reg R.requests) (.load (.reg R.start))) ::
  .scalar (.assign R.requests (.bin (.reg R.requests) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .branch ⟨.reg R.start, .lt, .reg R.stop⟩ Label.request.bytes ::
  .scalar (.store (.reg R.requests) (.lit 0)) ::
  .scalar (.assign R.requests (.bin (.reg R.requests) .add (.lit 1))) ::
  .jump Label.resume.bytes ::
  .label Label.definition.bytes :: definition

def missing : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 2)) ::
  .label Label.request.bytes :: request

def lookup : Cursor :=
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 4)), .eq, .lit 1⟩ Label.cycle.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 4)), .eq, .lit 2⟩ Label.resume.bytes ::
  .branch ⟨.reg R.sp, .eq, .lit 5128⟩ Label.deep.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 3)), .eq, .lit 0⟩ Label.missing.bytes ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 2))) ::
  .jump Label.visit.bytes ::
  .label Label.missing.bytes :: missing

def name : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .jump Label.intern.bytes ::
  .label Label.lookup.bytes :: lookup

def skip : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.skip.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.name.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 13⟩ Label.skip.bytes ::
  .label Label.name.bytes :: name

def keyword : Cursor :=
  .scalar (.assign R.kind (.lit 1)) ::
  .branch ⟨.reg R.split, .eq, .bin (.reg R.start) .add (.lit 3)⟩ Label.definition.bytes ::
  .branch ⟨.reg R.split, .eq, .bin (.reg R.start) .add (.lit 7)⟩ Label.theorem_kw.bytes ::
  .branch ⟨.reg R.split, .ne, .bin (.reg R.start) .add (.lit 6)⟩ Label.localLine.bytes ::
  .branch ⟨.load (.reg R.start), .ne, .lit 105⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 1)), .ne, .lit 109⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 2)), .ne, .lit 112⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 3)), .ne, .lit 111⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 4)), .ne, .lit 114⟩ Label.localLine.bytes ::
  .branch ⟨.load (.bin (.reg R.start) .add (.lit 5)), .ne, .lit 116⟩ Label.localLine.bytes ::
  .branch ⟨.reg R.pending, .ne, .lit 0⟩ Label.bad_import.bytes ::
  .branch ⟨.reg R.split, .eq, .reg R.stop⟩ Label.bad_import.bytes ::
  .scalar (.store (.bin (.reg R.sp) .add (.lit 1)) (.reg R.p)) ::
  .scalar (.assign R.p (.reg R.split)) ::
  .label Label.skip.bytes :: skip

def classify : Cursor :=
  .branch ⟨.reg R.start, .eq, .lit 0⟩ Label.next_line.bytes ::
  .branch ⟨.reg R.split, .ne, .lit 0⟩ Label.keyword.bytes ::
  .scalar (.assign R.split (.reg R.stop)) ::
  .label Label.keyword.bytes :: keyword

def comment : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.classify.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .ne, .lit 13⟩ Label.comment.bytes ::
  .label Label.classify.bytes :: classify

def space : Cursor :=
  .branch ⟨.reg R.split, .ne, .lit 0⟩ Label.scan.bytes ::
  .scalar (.assign R.split (.reg R.stop)) ::
  .jump Label.scan.bytes ::
  .label Label.comment.bytes :: comment

def extend : Cursor :=
  .scalar (.assign R.stop (.reg R.p)) ::
  .jump Label.scan.bytes ::
  .label Label.space.bytes :: space

def content : Cursor :=
  .branch ⟨.reg R.start, .ne, .lit 0⟩ Label.extend.bytes ::
  .scalar (.assign R.start (.bin (.reg R.p) .sub (.lit 1))) ::
  .label Label.extend.bytes :: extend

def scan : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.classify.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.ch, .eq, .lit 10⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 13⟩ Label.classify.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 35⟩ Label.comment.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.space.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.content.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 13⟩ Label.space.bytes ::
  .label Label.content.bytes :: content

def next_line : Cursor :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.done.bytes ::
  .scalar (.assign R.line (.reg R.p)) ::
  .scalar (.assign R.start (.lit 0)) ::
  .scalar (.assign R.stop (.lit 0)) ::
  .scalar (.assign R.split (.lit 0)) ::
  .label Label.scan.bytes :: scan

def begin_file : Cursor :=
  .scalar (.assign R.pending (.lit 0)) ::
  .label Label.next_line.bytes :: next_line

def visit : Cursor :=
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 1)) ::
  .scalar (.assign R.p (.load (.bin (.reg R.node) .add (.lit 3)))) ::
  .label Label.begin_file.bytes :: begin_file

def resolve : Cursor :=
  .scalar (.assign R.mode (.lit 2)) ::
  .scalar (.assign R.requests (.lit 1850000)) ::
  .scalar (.assign R.sp (.lit 5002)) ::
  .scalar (.assign R.node (.reg R.root)) ::
  .label Label.visit.bytes :: visit

def copy_sys : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.start))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .branch ⟨.reg R.start, .lt, .reg R.p⟩ Label.copy_sys.bytes ::
  .jump Label.success.bytes ::
  .label Label.resolve.bytes :: resolve

def sys_end : Cursor :=
  .branch ⟨.reg R.kind, .eq, .lit 0⟩ Label.resolve.bytes ::
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.copy_sys.bytes :: copy_sys

def opcode : Cursor :=
  .scalar (.assign R.kind (.lit 1)) ::
  .jump Label.sys.bytes ::
  .label Label.sys_end.bytes :: sys_end

def sys : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.sys_end.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.ch, .eq, .lit 32⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.resolve.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 13⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 65⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 70⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 73⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 76⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 77⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 80⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 82⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 83⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 84⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 87⟩ Label.opcode.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.resolve.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.resolve.bytes ::
  .label Label.opcode.bytes :: opcode

def next_file : Cursor :=
  .branch ⟨.reg R.p, .eq, .load (.bin (.reg R.node) .add (.lit 3))⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .scalar (.assign R.mode (.lit 1)) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 0⟩ Label.stem.bytes ::
  .scalar (.assign R.out (.lit 1048576)) ::
  .scalar (.assign R.p (.load (.bin (.reg R.root) .add (.lit 3)))) ::
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.kind (.lit 0)) ::
  .label Label.sys.bytes :: sys

def span : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.next_file.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 255⟩ Label.halt.bytes ::
  .scalar (.assign R.raw (.bin (.reg R.raw) .add (.lit 1))) ::
  .branch ⟨.reg R.raw, .gt, .reg R.budget⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .ge, .bin (.load (.bin (.reg R.node) .add (.lit 3))) .add (.lit 131072)⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.span.bytes ::
  .label Label.next_file.bytes :: next_file

def source : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.reg R.p)) ::
  .label Label.span.bytes :: span

def indexed_name : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.start⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .gt, .bin (.reg R.start) .add (.lit 255)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.mode, .ne, .lit 0⟩ Label.source.bytes ::
  .scalar (.assign R.root (.reg R.node)) ::
  .label Label.source.bytes :: source

def matched : Cursor :=
  .scalar (.assign R.link (.bin (.reg R.node) .add (.lit 2))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.letter.bytes ::
  .label Label.indexed_name.bytes :: indexed_name

def allocate : Cursor :=
  .scalar (.assign R.node (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 5))) ::
  .scalar (.store (.reg R.link) (.reg R.node)) ::
  .scalar (.store (.reg R.node) (.reg R.ch)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 0)) ::
  .label Label.matched.bytes :: matched

def sibling : Cursor :=
  .branch ⟨.reg R.node, .eq, .lit 0⟩ Label.allocate.bytes ::
  .branch ⟨.load (.reg R.node), .eq, .reg R.ch⟩ Label.matched.bytes ::
  .scalar (.assign R.link (.bin (.reg R.node) .add (.lit 1))) ::
  .scalar (.assign R.node (.load (.reg R.link))) ::
  .jump Label.sibling.bytes ::
  .label Label.allocate.bytes :: allocate

def accepted : Cursor :=
  .scalar (.assign R.node (.load (.reg R.link))) ::
  .label Label.sibling.bytes :: sibling

def letter : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .eq, .reg R.stop⟩ Label.lookup.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.indexed_name.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 255⟩ Label.halt.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 0⟩ Label.accepted.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.accepted.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.bad_name.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 97⟩ Label.accepted.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 90⟩ Label.bad_name.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 65⟩ Label.accepted.bytes ::
  .branch ⟨.reg R.p, .eq, .reg R.start⟩ Label.bad_name.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.bad_name.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.bad_name.bytes ::
  .label Label.accepted.bytes :: accepted

def intern : Cursor :=
  .scalar (.assign R.link (.lit 5000)) ::
  .label Label.letter.bytes :: letter

def stem : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.stop (.reg R.limit)) ::
  .label Label.intern.bytes :: intern

def init : Cursor :=
  .scalar (.assign R.raw (.lit 0)) ::
  .scalar (.assign R.mode (.lit 0)) ::
  .label Label.stem.bytes :: stem

def entry : Cursor :=
  .scalar (.store (.lit 524286) (.lit 5)) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.store (.lit 5000) (.lit 0)) ::
  .scalar (.assign R.heap (.lit 4800000)) ::
  .scalar (.assign R.p (.lit 524288)) ::
  .scalar (.assign R.limit (.lit 917504)) ::
  .scalar (.assign R.budget (.lit 131072)) ::
  .branch ⟨.load (.lit 524284), .ne, .lit 524288⟩ Label.init.bytes ::
  .scalar (.assign R.p (.lit 2700000)) ::
  .scalar (.assign R.limit (.lit 4797152)) ::
  .scalar (.assign R.budget (.lit 786432)) ::
  .label Label.init.bytes :: init

end B

def Label.cursor : Label → Cursor
  | .init => B.init
  | .stem => B.stem
  | .intern => B.intern
  | .letter => B.letter
  | .accepted => B.accepted
  | .sibling => B.sibling
  | .allocate => B.allocate
  | .matched => B.matched
  | .indexed_name => B.indexed_name
  | .source => B.source
  | .span => B.span
  | .next_file => B.next_file
  | .sys => B.sys
  | .opcode => B.opcode
  | .sys_end => B.sys_end
  | .copy_sys => B.copy_sys
  | .resolve => B.resolve
  | .visit => B.visit
  | .begin_file => B.begin_file
  | .next_line => B.next_line
  | .scan => B.scan
  | .content => B.content
  | .extend => B.extend
  | .space => B.space
  | .comment => B.comment
  | .classify => B.classify
  | .keyword => B.keyword
  | .skip => B.skip
  | .name => B.name
  | .lookup => B.lookup
  | .missing => B.missing
  | .request => B.request
  | .definition => B.definition
  | .theorem_kw => B.theorem_kw
  | .proof => B.proof
  | .localLine => B.localLine
  | .join => B.join
  | .first => B.first
  | .newline => B.newline
  | .boundary => B.boundary
  | .separator => B.separator
  | .copy => B.copy
  | .copy_line => B.copy_line
  | .done => B.done
  | .resume => B.resume
  | .finish => B.finish
  | .success => B.success
  | .batch => B.batch
  | .copy_request => B.copy_request
  | .publish => B.publish
  | .bad_name => B.bad_name
  | .bad_import => B.bad_import
  | .cycle => B.cycle
  | .deep => B.deep
  | .halt => B.halt

def Label.index : Label → Nat
  | .init => 11
  | .stem => 14
  | .intern => 17
  | .letter => 19
  | .accepted => 34
  | .sibling => 36
  | .allocate => 42
  | .matched => 51
  | .indexed_name => 55
  | .source => 61
  | .span => 64
  | .next_file => 74
  | .sys => 84
  | .opcode => 103
  | .sys_end => 106
  | .copy_sys => 110
  | .resolve => 116
  | .visit => 121
  | .begin_file => 125
  | .next_line => 127
  | .scan => 133
  | .content => 143
  | .extend => 146
  | .space => 149
  | .comment => 153
  | .classify => 159
  | .keyword => 163
  | .skip => 178
  | .name => 184
  | .lookup => 187
  | .missing => 194
  | .request => 196
  | .definition => 204
  | .theorem_kw => 209
  | .proof => 217
  | .localLine => 219
  | .join => 225
  | .first => 229
  | .newline => 232
  | .boundary => 235
  | .separator => 237
  | .copy => 239
  | .copy_line => 241
  | .done => 247
  | .resume => 252
  | .finish => 255
  | .success => 260
  | .batch => 265
  | .copy_request => 268
  | .publish => 274
  | .bad_name => 277
  | .bad_import => 279
  | .cycle => 282
  | .deep => 285
  | .halt => 288

set_option maxRecDepth 4096 in
/-- Every jump target is anchored in the actual program. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.ImportsGuest
