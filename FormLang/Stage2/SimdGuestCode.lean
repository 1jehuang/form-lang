import FormLang.Stage2.NamedControlRun

/-! Resolved commands of `bootstrap/simd.form` (slot 37). Each quoted cursor is
an actual suffix of `B.entry`. Indices count commands, including definitions,
not ISA rows. `SimdGuestSource` checks the entire listing against the file. -/
namespace FormLang.Stage2.SimdGuest
open NamedControl

abbrev St := NamedScalar.State 22
abbrev Cursor := List (Cmd 22)

namespace R
abbrev plan : Fin 22 := 0
abbrev image : Fin 22 := 1
abbrev body : Fin 22 := 2
abbrev «end» : Fin 22 := 3
abbrev rv : Fin 22 := 4
abbrev src : Fin 22 := 5
abbrev out : Fin 22 := 6
abbrev pc : Fin 22 := 7
abbrev row : Fin 22 := 8
abbrev width : Fin 22 := 9
abbrev op : Fin 22 := 10
abbrev d : Fin 22 := 11
abbrev a : Fin 22 := 12
abbrev b : Fin 22 := 13
abbrev n : Fin 22 := 14
abbrev i : Fin 22 := 15
abbrev j : Fin 22 := 16
abbrev k : Fin 22 := 17
abbrev val : Fin 22 := 18
abbrev addr : Fin 22 := 19
abbrev limit : Fin 22 := 20
abbrev table : Fin 22 := 21
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "plan", octets% "image", octets% "body", octets% "end",
   octets% "rv", octets% "src", octets% "out", octets% "pc",
   octets% "row", octets% "width", octets% "op", octets% "d",
   octets% "a", octets% "b", octets% "n", octets% "i",
   octets% "j", octets% "k", octets% "val", octets% "addr",
   octets% "limit", octets% "table"]

inductive Label where
  | fields | home | record | scalar_words | literal | subtract
  | arithmetic | memory | jump | backward | vector | binary
  | unary | init_width | span | validate | patch | move
  | complement | splat | initialize | zero | transfer | advance
  | emit | finish | branch | conditional | resolve | back
  | forward | next | payload | copy | halt

def Label.bytes : Label → NamedParse.Bytes
  | .fields => octets% "fields"
  | .home => octets% "home"
  | .record => octets% "record"
  | .scalar_words => octets% "scalar_words"
  | .literal => octets% "literal"
  | .subtract => octets% "subtract"
  | .arithmetic => octets% "arithmetic"
  | .memory => octets% "memory"
  | .jump => octets% "jump"
  | .backward => octets% "backward"
  | .vector => octets% "vector"
  | .binary => octets% "binary"
  | .unary => octets% "unary"
  | .init_width => octets% "init_width"
  | .span => octets% "span"
  | .validate => octets% "validate"
  | .patch => octets% "patch"
  | .move => octets% "move"
  | .complement => octets% "complement"
  | .splat => octets% "splat"
  | .initialize => octets% "initialize"
  | .zero => octets% "zero"
  | .transfer => octets% "transfer"
  | .advance => octets% "advance"
  | .emit => octets% "emit"
  | .finish => octets% "finish"
  | .branch => octets% "branch"
  | .conditional => octets% "conditional"
  | .resolve => octets% "resolve"
  | .back => octets% "back"
  | .forward => octets% "forward"
  | .next => octets% "next"
  | .payload => octets% "payload"
  | .copy => octets% "copy"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def publish : Cursor :=
  .scalar (.store (.lit 524285) (.bin (.reg R.out) .sub (.lit 9000000))) ::
  .scalar (.store (.lit 524287) (.bin (.reg R.limit) .sub (.lit 9000000))) ::
  .label Label.halt.bytes :: halt

def copy : Cursor :=
  .branch ⟨.load (.reg R.body), .gt, .lit 4294967295⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.limit) (.load (.reg R.body))) ::
  .scalar (.assign R.limit (.bin (.reg R.limit) .add (.lit 1))) ::
  .scalar (.assign R.body (.bin (.reg R.body) .add (.lit 1))) ::
  .branch ⟨.reg R.body, .le, .reg R.end⟩ Label.copy.bytes ::
  publish

def payload : Cursor :=
  .scalar (.assign R.limit (.reg R.out)) ::
  .label Label.copy.bytes :: copy

def next : Cursor :=
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .scalar (.assign R.j (.bin (.reg R.j) .add (.lit 4))) ::
  .jump Label.branch.bytes ::
  .label Label.payload.bytes :: payload

def forward : Cursor :=
  .branch ⟨.reg R.k, .lt, .reg R.i⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.j) .add (.lit 3)) (.bin (.reg R.k) .sub (.reg R.i))) ::
  .label Label.next.bytes :: next

def back : Cursor :=
  .branch ⟨.reg R.k, .ge, .reg R.i⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.j) .add (.lit 2)) (.bin (.reg R.i) .sub (.reg R.k))) ::
  .jump Label.next.bytes ::
  .label Label.forward.bytes :: forward

def resolve : Cursor :=
  .branch ⟨.reg R.k, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.k, .gt, .reg R.pc⟩ Label.halt.bytes ::
  .scalar (.assign R.k (.load (.bin (.lit 8900000) .add (.reg R.k)))) ::
  .branch ⟨.reg R.k, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.k (.bin (.reg R.k) .sub (.lit 1))) ::
  .branch ⟨.load (.reg R.j), .eq, .lit 6⟩ Label.forward.bytes ::
  .branch ⟨.load (.bin (.reg R.j) .add (.lit 1)), .eq, .lit 1⟩ Label.back.bytes ::
  .branch ⟨.reg R.k, .lt, .reg R.i⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.j) .add (.lit 2)) (.bin (.reg R.k) .sub (.reg R.i))) ::
  .jump Label.next.bytes ::
  .label Label.back.bytes :: back

def conditional : Cursor :=
  .scalar (.assign R.k (.load (.bin (.reg R.j) .add (.lit 3)))) ::
  .label Label.resolve.bytes :: resolve

def branch : Cursor :=
  .branch ⟨.reg R.j, .eq, .reg R.out⟩ Label.payload.bytes ::
  .branch ⟨.load (.reg R.j), .eq, .lit 6⟩ Label.conditional.bytes ::
  .branch ⟨.load (.reg R.j), .ne, .lit 7⟩ Label.next.bytes ::
  .scalar (.assign R.k (.load (.bin (.reg R.j) .add (.lit 2)))) ::
  .jump Label.resolve.bytes ::
  .label Label.conditional.bytes :: conditional

def finish : Cursor :=
  .branch ⟨.reg R.plan, .ne, .reg R.image⟩ Label.halt.bytes ::
  .branch ⟨.reg R.row, .le, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.reg R.rv, .ne, .reg R.end⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.lit 0)) ::
  .scalar (.assign R.j (.lit 9000000)) ::
  .label Label.branch.bytes :: branch

def emit : Cursor :=
  .scalar (.store (.reg R.out) (.reg R.op)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.reg R.d)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.reg R.b)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 4))) ::
  .scalar (.assign R.row (.bin (.reg R.row) .add (.lit 1))) ::
  .scalar (.assign R.src (.bin (.reg R.src) .add (.lit 4))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .jump Label.record.bytes ::
  .label Label.finish.bytes :: finish

def advance : Cursor :=
  .scalar (.assign R.rv (.bin (.reg R.rv) .add (.reg R.width))) ::
  .label Label.emit.bytes :: emit

def transfer : Cursor :=
  .scalar (.assign R.addr (.load (.bin (.lit 8950300) .add (.reg R.a)))) ::
  .scalar (.store (.reg R.rv) (.bin (.lit 1079395) .add (.reg R.addr))) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 1)) (.bin (.lit 2123875) .add (.reg R.addr))) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 2)) (.bin (.lit 3754951187) .add (.reg R.addr))) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 3)) (.lit 2258019)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 4)) (.lit 1048691)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 5)) (.bin (.lit 3150355) .add (.reg R.addr))) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 6)) (.lit 3277363)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 7)) (.bin (.lit 33714183) .add (.reg R.val))) ::
  .branch ⟨.reg R.op, .eq, .lit 20⟩ Label.advance.bytes ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 7)) (.bin (.lit 33714215) .add (.reg R.val))) ::
  .label Label.advance.bytes :: advance

def zero : Cursor :=
  .scalar (.store (.bin (.bin (.reg R.rv) .add (.lit 10)) .add (.reg R.i)) (.bin (.lit 1577070679) .add (.load (.bin (.lit 8950000) .add (.reg R.i))))) ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .branch ⟨.reg R.i, .lt, .reg R.n⟩ Label.zero.bytes ::
  .jump Label.advance.bytes ::
  .label Label.transfer.bytes :: transfer

def «initialize» : Cursor :=
  .scalar (.store (.reg R.rv) (.lit 536871443)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 1)) (.lit 268574835)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 2)) (.lit 3448926807)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 3)) (.lit 4290904595)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 4)) (.lit 132195)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 5)) (.lit 1048691)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 6)) (.lit 16777399)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 7)) (.lit 4291854483)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 8)) (.lit 4407)) ::
  .scalar (.store (.bin (.reg R.rv) .add (.lit 9)) (.lit 4291887379)) ::
  .scalar (.assign R.i (.lit 0)) ::
  .label Label.zero.bytes :: zero

def splat : Cursor :=
  .scalar (.store (.reg R.rv) (.bin (.bin (.lit 1577074775) .add (.reg R.val)) .add (.load (.bin (.lit 8950300) .add (.reg R.a))))) ::
  .jump Label.advance.bytes ::
  .label Label.initialize.bytes :: «initialize»

def complement : Cursor :=
  .scalar (.store (.reg R.rv) (.bin (.bin (.lit 772780119) .add (.reg R.val)) .add (.load (.bin (.lit 8950100) .add (.reg R.a))))) ::
  .jump Label.advance.bytes ::
  .label Label.splat.bytes :: splat

def move : Cursor :=
  .scalar (.store (.reg R.rv) (.bin (.bin (.lit 1577058391) .add (.reg R.val)) .add (.load (.bin (.lit 8950200) .add (.reg R.a))))) ::
  .jump Label.advance.bytes ::
  .label Label.complement.bytes :: complement

def binary_patch : Cursor :=
  .scalar (.store (.reg R.rv) (.bin (.bin (.bin (.load (.bin (.lit 8950400) .add (.reg R.op))) .add (.reg R.val)) .add (.load (.bin (.lit 8950100) .add (.reg R.a)))) .add (.load (.bin (.lit 8950200) .add (.reg R.b))))) ::
  .jump Label.advance.bytes ::
  .label Label.move.bytes :: move

def patch : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 16⟩ Label.initialize.bytes ::
  .scalar (.assign R.val (.load (.bin (.lit 8950000) .add (.reg R.d)))) ::
  .branch ⟨.reg R.op, .eq, .lit 17⟩ Label.move.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 18⟩ Label.complement.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 19⟩ Label.splat.bytes ::
  .branch ⟨.reg R.op, .lt, .lit 22⟩ Label.transfer.bytes ::
  binary_patch

def validate_next : Cursor :=
  .scalar (.assign R.src (.bin (.reg R.src) .add (.lit 4))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.store (.bin (.lit 8900000) .add (.reg R.pc)) (.lit 0)) ::
  .jump Label.validate.bytes ::
  .label Label.patch.bytes :: patch

def validate : Cursor :=
  .branch ⟨.bin (.reg R.src) .add (.lit 4), .gt, .reg R.body⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.src), .ne, .lit 5⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.src) .add (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.src) .add (.lit 2)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.src) .add (.lit 3)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.table) .add (.reg R.pc)), .ne, .bin (.bin (.bin (.lit 5248000) .add (.reg R.rv)) .add (.reg R.i)) .sub (.reg R.body)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.rv) .add (.reg R.i)), .ne, .lit 301990003⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .branch ⟨.reg R.i, .eq, .reg R.width⟩ Label.patch.bytes ::
  validate_next

def span : Cursor :=
  .branch ⟨.bin (.reg R.rv) .add (.reg R.width), .gt, .reg R.end⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.lit 0)) ::
  .label Label.validate.bytes :: validate

def init_width : Cursor :=
  .branch ⟨.reg R.pc, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.a, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.width (.bin (.lit 10) .add (.reg R.n))) ::
  .label Label.span.bytes :: span

def unary : Cursor :=
  .branch ⟨.reg R.a, .ge, .reg R.n⟩ Label.halt.bytes ::
  .jump Label.span.bytes ::
  .label Label.init_width.bytes :: init_width

def binary : Cursor :=
  .branch ⟨.reg R.b, .ge, .reg R.n⟩ Label.halt.bytes ::
  .label Label.unary.bytes :: unary

def vector_width : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 16⟩ Label.init_width.bytes ::
  .branch ⟨.reg R.op, .lt, .lit 17⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .gt, .lit 29⟩ Label.halt.bytes ::
  .branch ⟨.reg R.d, .ge, .reg R.n⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .ge, .lit 22⟩ Label.binary.bytes ::
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .lt, .lit 19⟩ Label.unary.bytes ::
  .branch ⟨.reg R.a, .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 19⟩ Label.span.bytes ::
  .scalar (.assign R.width (.lit 8)) ::
  .jump Label.span.bytes ::
  .label Label.binary.bytes :: binary

def vector : Cursor :=
  .branch ⟨.bin (.reg R.plan) .add (.lit 4), .gt, .reg R.image⟩ Label.halt.bytes ::
  .scalar (.assign R.op (.load (.reg R.plan))) ::
  .scalar (.assign R.d (.load (.bin (.reg R.plan) .add (.lit 1)))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.plan) .add (.lit 2)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.plan) .add (.lit 3)))) ::
  .scalar (.assign R.plan (.bin (.reg R.plan) .add (.lit 4))) ::
  .scalar (.assign R.width (.lit 1)) ::
  vector_width

def backward : Cursor :=
  .branch ⟨.reg R.a, .gt, .reg R.pc⟩ Label.halt.bytes ::
  .scalar (.assign R.a (.bin (.reg R.pc) .sub (.reg R.a))) ::
  .jump Label.emit.bytes ::
  .label Label.vector.bytes :: vector

def jump : Cursor :=
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.a, .gt, .lit 16384⟩ Label.halt.bytes ::
  .branch ⟨.reg R.d, .eq, .lit 1⟩ Label.backward.bytes ::
  .branch ⟨.reg R.d, .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.a (.bin (.reg R.pc) .add (.reg R.a))) ::
  .jump Label.emit.bytes ::
  .label Label.backward.bytes :: backward

def memory : Cursor :=
  .branch ⟨.reg R.width, .ne, .lit 3⟩ Label.halt.bytes ::
  .branch ⟨.reg R.a, .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.halt.bytes ::
  .jump Label.emit.bytes ::
  .label Label.jump.bytes :: jump

def arithmetic : Cursor :=
  .branch ⟨.reg R.a, .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.reg R.b, .gt, .lit 26⟩ Label.halt.bytes ::
  .jump Label.emit.bytes ::
  .label Label.memory.bytes :: memory

def subtract : Cursor :=
  .branch ⟨.reg R.width, .ne, .lit 4⟩ Label.halt.bytes ::
  .label Label.arithmetic.bytes :: arithmetic

def literal : Cursor :=
  .branch ⟨.reg R.b, .ne, .lit 0⟩ Label.halt.bytes ::
  .jump Label.emit.bytes ::
  .label Label.subtract.bytes :: subtract

def scalar_done : Cursor :=
  .scalar (.assign R.rv (.bin (.reg R.rv) .add (.reg R.width))) ::
  .branch ⟨.reg R.d, .gt, .lit 26⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 0⟩ Label.literal.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 2⟩ Label.subtract.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 3⟩ Label.memory.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 4⟩ Label.memory.bytes ::
  .branch ⟨.reg R.width, .ne, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 7⟩ Label.jump.bytes ::
  .branch ⟨.reg R.op, .ne, .lit 6⟩ Label.arithmetic.bytes ::
  .branch ⟨.reg R.a, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.b, .gt, .lit 16384⟩ Label.halt.bytes ::
  .scalar (.assign R.b (.bin (.reg R.pc) .add (.reg R.b))) ::
  .jump Label.emit.bytes ::
  .label Label.literal.bytes :: literal

def scalar_words : Cursor :=
  .branch ⟨.load (.bin (.reg R.rv) .add (.reg R.i)), .eq, .lit 301990003⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .branch ⟨.reg R.i, .lt, .reg R.width⟩ Label.scalar_words.bytes ::
  scalar_done

def scalar : Cursor :=
  .branch ⟨.reg R.op, .gt, .lit 7⟩ Label.halt.bytes ::
  .scalar (.assign R.width (.bin (.load (.bin (.bin (.reg R.table) .add (.reg R.pc)) .add (.lit 1))) .sub (.load (.bin (.reg R.table) .add (.reg R.pc))))) ::
  .branch ⟨.reg R.width, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.width, .gt, .lit 8⟩ Label.halt.bytes ::
  .branch ⟨.bin (.reg R.rv) .add (.reg R.width), .gt, .reg R.end⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.lit 0)) ::
  .label Label.scalar_words.bytes :: scalar_words

def read : Cursor :=
  .branch ⟨.reg R.rv, .ge, .reg R.end⟩ Label.halt.bytes ::
  .branch ⟨.bin (.reg R.src) .add (.lit 4), .gt, .reg R.body⟩ Label.halt.bytes ::
  .scalar (.assign R.op (.load (.reg R.src))) ::
  .scalar (.assign R.d (.load (.bin (.reg R.src) .add (.lit 1)))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.src) .add (.lit 2)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.src) .add (.lit 3)))) ::
  .branch ⟨.reg R.op, .eq, .lit 5⟩ Label.vector.bytes ::
  scalar

def record : Cursor :=
  .scalar (.store (.bin (.lit 8900000) .add (.reg R.pc)) (.bin (.reg R.row) .add (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.table) .add (.reg R.pc)), .ne, .bin (.bin (.lit 5248000) .add (.reg R.rv)) .sub (.reg R.body)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.src, .eq, .reg R.body⟩ Label.finish.bytes ::
  read

def cursors : Cursor :=
  .scalar (.assign R.src (.reg R.image)) ::
  .scalar (.assign R.rv (.reg R.body)) ::
  .scalar (.assign R.out (.lit 9000000)) ::
  .scalar (.assign R.row (.lit 0)) ::
  .scalar (.assign R.pc (.lit 0)) ::
  .label Label.record.bytes :: record

def opcodes : Cursor :=
  .scalar (.store (.lit 8950422) (.lit 33554519)) ::
  .scalar (.store (.lit 8950423) (.lit 167772247)) ::
  .scalar (.store (.lit 8950424) (.lit 2516590679)) ::
  .scalar (.store (.lit 8950425) (.lit 637534295)) ::
  .scalar (.store (.lit 8950426) (.lit 704643159)) ::
  .scalar (.store (.lit 8950427) (.lit 771752023)) ::
  .scalar (.store (.lit 8950428) (.lit 2516582487)) ::
  .scalar (.store (.lit 8950429) (.lit 2717909079)) ::
  cursors

def home : Cursor :=
  .scalar (.store (.bin (.lit 8950300) .add (.reg R.i)) (.reg R.val)) ::
  .scalar (.assign R.val (.bin (.reg R.val) .add (.lit 32768))) ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .branch ⟨.reg R.i, .lt, .lit 27⟩ Label.home.bytes ::
  opcodes

def homes : Cursor :=
  .scalar (.assign R.i (.lit 0)) ::
  .scalar (.assign R.val (.lit 163840)) ::
  .label Label.home.bytes :: home

def fields : Cursor :=
  .scalar (.store (.bin (.lit 8950000) .add (.reg R.i)) (.reg R.val)) ::
  .scalar (.store (.bin (.lit 8950100) .add (.reg R.i)) (.reg R.j)) ::
  .scalar (.store (.bin (.lit 8950200) .add (.reg R.i)) (.reg R.k)) ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .scalar (.assign R.val (.bin (.reg R.val) .add (.lit 256))) ::
  .scalar (.assign R.j (.bin (.reg R.j) .add (.lit 2097152))) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 65536))) ::
  .branch ⟨.reg R.i, .lt, .lit 16⟩ Label.fields.bytes ::
  homes

def setup : Cursor :=
  .scalar (.assign R.i (.lit 0)) ::
  .scalar (.assign R.val (.lit 0)) ::
  .scalar (.assign R.j (.lit 0)) ::
  .scalar (.assign R.k (.lit 0)) ::
  .label Label.fields.bytes :: fields

def markers : Cursor :=
  .branch ⟨.load (.reg R.end), .ne, .lit 115⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.plan), .ne, .lit 16⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.image), .ne, .lit 5⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.body), .ne, .lit 301990003⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.load (.bin (.reg R.plan) .add (.lit 1)))) ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.n, .gt, .lit 16⟩ Label.halt.bytes ::
  setup

def pointers : Cursor :=
  .scalar (.assign R.image (.bin (.reg R.plan) .add (.load (.lit 8500000)))) ::
  .scalar (.assign R.body (.bin (.reg R.image) .add (.load (.lit 8500001)))) ::
  .scalar (.assign R.end (.bin (.bin (.reg R.body) .add (.load (.lit 8500002))) .sub (.lit 1))) ::
  .scalar (.assign R.table (.bin (.reg R.end) .add (.lit 1))) ::
  markers

def entry : Cursor :=
  .scalar (.store (.lit 524285) (.lit 0)) ::
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.assign R.plan (.lit 8500003)) ::
  .branch ⟨.load (.lit 8500000), .lt, .lit 4⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500000), .gt, .lit 65536⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500001), .lt, .lit 4⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500001), .gt, .lit 65536⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500002), .lt, .lit 2⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500002), .gt, .lit 241664⟩ Label.halt.bytes ::
  pointers

end B

def Label.cursor : Label → Cursor
  | .fields => B.fields
  | .home => B.home
  | .record => B.record
  | .scalar_words => B.scalar_words
  | .literal => B.literal
  | .subtract => B.subtract
  | .arithmetic => B.arithmetic
  | .memory => B.memory
  | .jump => B.jump
  | .backward => B.backward
  | .vector => B.vector
  | .binary => B.binary
  | .unary => B.unary
  | .init_width => B.init_width
  | .span => B.span
  | .validate => B.validate
  | .patch => B.patch
  | .move => B.move
  | .complement => B.complement
  | .splat => B.splat
  | .initialize => B.initialize
  | .zero => B.zero
  | .transfer => B.transfer
  | .advance => B.advance
  | .emit => B.emit
  | .finish => B.finish
  | .branch => B.branch
  | .conditional => B.conditional
  | .resolve => B.resolve
  | .back => B.back
  | .forward => B.forward
  | .next => B.next
  | .payload => B.payload
  | .copy => B.copy
  | .halt => B.halt

def Label.index : Label → Nat
  | .fields => 25
  | .home => 36
  | .record => 54
  | .scalar_words => 71
  | .literal => 88
  | .subtract => 91
  | .arithmetic => 93
  | .memory => 97
  | .jump => 102
  | .backward => 109
  | .vector => 113
  | .binary => 132
  | .unary => 134
  | .init_width => 137
  | .span => 142
  | .validate => 145
  | .patch => 159
  | .move => 168
  | .complement => 171
  | .splat => 174
  | .initialize => 177
  | .zero => 189
  | .transfer => 194
  | .advance => 206
  | .emit => 208
  | .finish => 218
  | .branch => 224
  | .conditional => 230
  | .resolve => 232
  | .back => 243
  | .forward => 247
  | .next => 250
  | .payload => 254
  | .copy => 256
  | .halt => 264

set_option maxRecDepth 4096 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.SimdGuest
