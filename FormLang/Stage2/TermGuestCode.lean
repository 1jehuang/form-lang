import FormLang.Stage2.NamedControlRun

/-!
# Resolved named-control commands of `bootstrap/term.form`

The register numbers are declaration-order indices. Each `B` cursor is
an actual suffix of `B.entry`, not a separately executable block. Label
positions count source commands, **including** definitions, not ISA rows.
`TermGuestSource` checks this entire listing against the shipped source.
-/
namespace FormLang.Stage2.TermGuest
open NamedControl

abbrev St := NamedScalar.State 21
abbrev Cursor := List (Cmd 21)

namespace R
abbrev pc : Fin 21 := 0
abbrev endPC : Fin 21 := 1
abbrev sp : Fin 21 := 2
abbrev floor : Fin 21 := 3
abbrev ctx : Fin 21 := 4
abbrev globals : Fin 21 := 5
abbrev heap : Fin 21 := 6
abbrev fuel : Fin 21 := 7
abbrev op : Fin 21 := 8
abbrev arg : Fin 21 := 9
abbrev tag : Fin 21 := 10
abbrev a : Fin 21 := 11
abbrev b : Fin 21 := 12
abbrev node : Fin 21 := 13
abbrev sub : Fin 21 := 14
abbrev cut : Fin 21 := 15
abbrev lift : Fin 21 := 16
abbrev k : Fin 21 := 17
abbrev p : Fin 21 := 18
abbrev q : Fin 21 := 19
abbrev slots : Fin 21 := 20
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "pc", octets% "end", octets% "sp", octets% "floor",
   octets% "ctx", octets% "globals", octets% "heap", octets% "fuel",
   octets% "op", octets% "arg", octets% "tag", octets% "a",
   octets% "b", octets% "node", octets% "sub", octets% "cut",
   octets% "lift", octets% "k", octets% "p", octets% "q",
   octets% "slots"]

inductive Label where
  | small | frame | cold | clear_memo | read | compare | unmark | roots | trace | older |
  move | moved | skip_move | relocate | reindex | next_index | univ | with_sort | localVar
  | with_local_type | globalVar | openBinder | closeBinder | pi | lam | with_function_type
  | app | with_result_type | push | intern | bucket | composite | splitBucket | fallback |
  lookup | search | next | allocate | link_node | free_start | max_index | free_index |
  found | rewrite | below128 | below64 | below32 | below16 | below8 | below4 | below2 |
  below1 | miss | var | substitute | insert | left_done | right | right_done | result |
  remember | finish | reject | halt

def Label.bytes : Label → NamedParse.Bytes
  | .small => octets% "small"
  | .frame => octets% "frame"
  | .cold => octets% "cold"
  | .clear_memo => octets% "clear_memo"
  | .read => octets% "read"
  | .compare => octets% "compare"
  | .unmark => octets% "unmark"
  | .roots => octets% "roots"
  | .trace => octets% "trace"
  | .older => octets% "older"
  | .move => octets% "move"
  | .moved => octets% "moved"
  | .skip_move => octets% "skip_move"
  | .relocate => octets% "relocate"
  | .reindex => octets% "reindex"
  | .next_index => octets% "next_index"
  | .univ => octets% "universe"
  | .with_sort => octets% "with_sort"
  | .localVar => octets% "local"
  | .with_local_type => octets% "with_local_type"
  | .globalVar => octets% "global"
  | .openBinder => octets% "open"
  | .closeBinder => octets% "close"
  | .pi => octets% "pi"
  | .lam => octets% "lambda"
  | .with_function_type => octets% "with_function_type"
  | .app => octets% "apply"
  | .with_result_type => octets% "with_result_type"
  | .push => octets% "push"
  | .intern => octets% "intern"
  | .bucket => octets% "bucket"
  | .composite => octets% "composite"
  | .splitBucket => octets% "split"
  | .fallback => octets% "fallback"
  | .lookup => octets% "lookup"
  | .search => octets% "search"
  | .next => octets% "next"
  | .allocate => octets% "allocate"
  | .link_node => octets% "link_node"
  | .free_start => octets% "free_start"
  | .max_index => octets% "max_index"
  | .free_index => octets% "free_index"
  | .found => octets% "found"
  | .rewrite => octets% "rewrite"
  | .below128 => octets% "below128"
  | .below64 => octets% "below64"
  | .below32 => octets% "below32"
  | .below16 => octets% "below16"
  | .below8 => octets% "below8"
  | .below4 => octets% "below4"
  | .below2 => octets% "below2"
  | .below1 => octets% "below1"
  | .miss => octets% "miss"
  | .var => octets% "variable"
  | .substitute => octets% "substitute"
  | .insert => octets% "insert"
  | .left_done => octets% "left_done"
  | .right => octets% "right"
  | .right_done => octets% "right_done"
  | .result => octets% "result"
  | .remember => octets% "remember"
  | .finish => octets% "finish"
  | .reject => octets% "reject"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def reject : Cursor :=
  .scalar (.store (.lit 524286) (.bin (.reg R.globals) .add (.lit 1))) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .label Label.halt.bytes :: halt

def finish : Cursor :=
  .branch ⟨.reg R.globals, .eq, .lit 0⟩ Label.reject.bytes ::
  .branch ⟨.reg R.ctx, .ne, .lit 50000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.sp, .ne, .lit 100000⟩ Label.reject.bytes ::
  .scalar (.store (.lit 524286) (.reg R.globals)) ::
  .scalar (.store (.lit 524287) (.lit 1)) ::
  .jump Label.halt.bytes ::
  .label Label.reject.bytes :: reject

def remember : Cursor :=
  .scalar (.assign R.k (.bin (.reg R.k) .sub (.lit 5))) ::
  .scalar (.assign R.p (.load (.bin (.reg R.k) .add (.lit 4)))) ::
  .scalar (.store (.reg R.p) (.load (.reg R.k))) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.load (.bin (.reg R.k) .add (.lit 1)))) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 2)) (.load (.bin (.reg R.k) .add (.lit 2)))) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 3)) (.load (.bin (.reg R.k) .add (.lit 3)))) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 4)) (.reg R.node)) ::
  .jump Label.result.bytes ::
  .label Label.finish.bytes :: finish

def result : Cursor :=
  .scalar (.assign R.k (.bin (.reg R.k) .sub (.lit 1))) ::
  .scalar (.assign R.p (.load (.reg R.k))) ::
  .branch ⟨.reg R.p, .eq, .lit 1⟩ Label.with_sort.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 2⟩ Label.with_local_type.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 3⟩ Label.with_function_type.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 4⟩ Label.with_result_type.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 5⟩ Label.left_done.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 6⟩ Label.right_done.bytes ::
  .branch ⟨.reg R.p, .eq, .lit 7⟩ Label.remember.bytes ::
  .branch ⟨.reg R.p, .ne, .lit 0⟩ Label.reject.bytes ::
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 1))) ::
  .jump Label.read.bytes ::
  .label Label.remember.bytes :: remember

def right_done : Cursor :=
  .scalar (.assign R.k (.bin (.reg R.k) .sub (.lit 2))) ::
  .scalar (.assign R.tag (.load (.reg R.k))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.k) .add (.lit 1)))) ::
  .scalar (.assign R.b (.reg R.node)) ::
  .jump Label.intern.bytes ::
  .label Label.result.bytes :: result

def right : Cursor :=
  .scalar (.store (.bin (.reg R.k) .sub (.lit 4)) (.reg R.node)) ::
  .scalar (.assign R.node (.reg R.p)) ::
  .scalar (.store (.bin (.reg R.k) .sub (.lit 3)) (.lit 6)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .sub (.lit 2))) ::
  .jump Label.rewrite.bytes ::
  .label Label.right_done.bytes :: right_done

def left_done : Cursor :=
  .scalar (.assign R.p (.load (.bin (.reg R.k) .sub (.lit 4)))) ::
  .scalar (.assign R.sub (.load (.bin (.reg R.k) .sub (.lit 3)))) ::
  .scalar (.assign R.cut (.load (.bin (.reg R.k) .sub (.lit 2)))) ::
  .scalar (.assign R.lift (.load (.bin (.reg R.k) .sub (.lit 1)))) ::
  .branch ⟨.load (.bin (.reg R.k) .sub (.lit 5)), .eq, .lit 4⟩ Label.right.bytes ::
  .scalar (.assign R.cut (.bin (.reg R.cut) .add (.lit 1))) ::
  .label Label.right.bytes :: right

def insert : Cursor :=
  .scalar (.assign R.node (.reg R.sub)) ::
  .branch ⟨.reg R.cut, .eq, .lit 0⟩ Label.result.bytes ::
  .scalar (.assign R.lift (.reg R.cut)) ::
  .scalar (.assign R.cut (.lit 0)) ::
  .scalar (.assign R.sub (.lit 0)) ::
  .jump Label.rewrite.bytes ::
  .label Label.left_done.bytes :: left_done

def substitute : Cursor :=
  .branch ⟨.reg R.a, .eq, .bin (.reg R.cut) .add (.lit 1)⟩ Label.insert.bytes ::
  .scalar (.assign R.a (.bin (.reg R.a) .sub (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.insert.bytes :: insert

def var : Cursor :=
  .scalar (.assign R.a (.load (.bin (.reg R.node) .add (.lit 1)))) ::
  .scalar (.assign R.b (.lit 0)) ::
  .branch ⟨.reg R.sub, .ne, .lit 0⟩ Label.substitute.bytes ::
  .scalar (.assign R.a (.bin (.reg R.a) .add (.reg R.lift))) ::
  .jump Label.intern.bytes ::
  .label Label.substitute.bytes :: substitute

def miss : Cursor :=
  .branch ⟨.reg R.k, .ge, .lit 2499994⟩ Label.reject.bytes ::
  .scalar (.store (.reg R.k) (.reg R.node)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 1)) (.reg R.sub)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 2)) (.reg R.cut)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 3)) (.reg R.lift)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 4)) (.reg R.p)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 5)) (.lit 7)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 6))) ::
  .scalar (.store (.reg R.k) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 1)) (.load (.bin (.reg R.node) .add (.lit 2)))) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 2)) (.reg R.sub)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 3)) (.reg R.cut)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 4)) (.reg R.lift)) ::
  .scalar (.store (.bin (.reg R.k) .add (.lit 5)) (.lit 5)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 6))) ::
  .scalar (.assign R.node (.load (.bin (.reg R.node) .add (.lit 1)))) ::
  .jump Label.rewrite.bytes ::
  .label Label.var.bytes :: var

def below1 : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 2500100))) ::
  .branch ⟨.load (.reg R.p), .ne, .reg R.node⟩ Label.miss.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .reg R.sub⟩ Label.miss.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .ne, .reg R.cut⟩ Label.miss.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .ne, .reg R.lift⟩ Label.miss.bytes ::
  .scalar (.assign R.node (.load (.bin (.reg R.p) .add (.lit 4)))) ::
  .jump Label.result.bytes ::
  .label Label.miss.bytes :: miss

def below2 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 98304⟩ Label.below1.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 98304))) ::
  .label Label.below1.bytes :: below1

def below4 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 196608⟩ Label.below2.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 196608))) ::
  .label Label.below2.bytes :: below2

def below8 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 393216⟩ Label.below4.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 393216))) ::
  .label Label.below4.bytes :: below4

def below16 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 786432⟩ Label.below8.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 786432))) ::
  .label Label.below8.bytes :: below8

def below32 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 1572864⟩ Label.below16.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 1572864))) ::
  .label Label.below16.bytes :: below16

def below64 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 3145728⟩ Label.below32.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 3145728))) ::
  .label Label.below32.bytes :: below32

def below128 : Cursor :=
  .branch ⟨.reg R.p, .lt, .lit 6291456⟩ Label.below64.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 6291456))) ::
  .label Label.below64.bytes :: below64

def rewrite : Cursor :=
  .branch ⟨.reg R.fuel, .eq, .lit 0⟩ Label.reject.bytes ::
  .scalar (.assign R.fuel (.bin (.reg R.fuel) .sub (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 5)), .le, .reg R.cut⟩ Label.result.bytes ::
  .scalar (.assign R.tag (.load (.reg R.node))) ::
  .branch ⟨.reg R.tag, .eq, .lit 1⟩ Label.var.bytes ::
  .scalar (.assign R.p (.bin (.reg R.node) .sub (.lit 2600000))) ::
  .branch ⟨.reg R.p, .lt, .lit 12582912⟩ Label.below128.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 12582912))) ::
  .label Label.below128.bytes :: below128

def found : Cursor :=
  .branch ⟨.reg R.tag, .ne, .lit 1⟩ Label.result.bytes ::
  .branch ⟨.reg R.a, .ge, .reg R.slots⟩ Label.result.bytes ::
  .scalar (.store (.bin (.lit 75000) .add (.reg R.a)) (.reg R.node)) ::
  .jump Label.result.bytes ::
  .label Label.rewrite.bytes :: rewrite

def free_index : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 5)) (.reg R.q)) ::
  .label Label.found.bytes :: found

def max_index : Cursor :=
  .branch ⟨.reg R.q, .ge, .load (.bin (.reg R.a) .add (.lit 5))⟩ Label.free_index.bytes ::
  .scalar (.assign R.q (.load (.bin (.reg R.a) .add (.lit 5)))) ::
  .label Label.free_index.bytes :: free_index

def free_start : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 9⟩ Label.next_index.bytes ::
  .scalar (.assign R.q (.lit 0)) ::
  .branch ⟨.reg R.tag, .eq, .lit 0⟩ Label.free_index.bytes ::
  .scalar (.assign R.q (.reg R.a)) ::
  .branch ⟨.reg R.tag, .eq, .lit 1⟩ Label.free_index.bytes ::
  .scalar (.assign R.q (.load (.bin (.reg R.b) .add (.lit 5)))) ::
  .branch ⟨.reg R.tag, .eq, .lit 4⟩ Label.max_index.bytes ::
  .scalar (.assign R.q (.bin (.reg R.q) .sub (.lit 1))) ::
  .label Label.max_index.bytes :: max_index

def link_node : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.load (.reg R.p))) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 0)) ::
  .scalar (.store (.reg R.p) (.reg R.node)) ::
  .branch ⟨.reg R.node, .ge, .lit 2750000⟩ Label.free_start.bytes ::
  .scalar (.store (.bin (.lit 75000) .add (.reg R.slots)) (.lit 0)) ::
  .scalar (.assign R.slots (.bin (.reg R.slots) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.node) .add (.lit 14010000))) ::
  .scalar (.store (.bin (.reg R.q) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.q) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.q) .add (.lit 4)) (.lit 0)) ::
  .label Label.free_start.bytes :: free_start

def allocate : Cursor :=
  .branch ⟨.reg R.heap, .ge, .lit 16600000⟩ Label.reject.bytes ::
  .scalar (.assign R.node (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 6))) ::
  .scalar (.store (.reg R.node) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 1)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 2)) (.reg R.b)) ::
  .label Label.link_node.bytes :: link_node

def next : Cursor :=
  .branch ⟨.reg R.fuel, .eq, .lit 0⟩ Label.reject.bytes ::
  .scalar (.assign R.fuel (.bin (.reg R.fuel) .sub (.lit 1))) ::
  .scalar (.assign R.node (.load (.bin (.reg R.node) .add (.lit 3)))) ::
  .jump Label.search.bytes ::
  .label Label.allocate.bytes :: allocate

def search : Cursor :=
  .branch ⟨.reg R.node, .eq, .lit 0⟩ Label.allocate.bytes ::
  .branch ⟨.load (.reg R.node), .ne, .reg R.tag⟩ Label.next.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 1)), .ne, .reg R.a⟩ Label.next.bytes ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 2)), .eq, .reg R.b⟩ Label.found.bytes ::
  .label Label.next.bytes :: next

def lookup : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 9⟩ Label.link_node.bytes ::
  .scalar (.assign R.node (.load (.reg R.p))) ::
  .label Label.search.bytes :: search

def fallback : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .label Label.lookup.bytes :: lookup

def splitBucket : Cursor :=
  .branch ⟨.reg R.p, .ge, .lit 2750000⟩ Label.fallback.bytes ::
  .scalar (.assign R.p (.bin (.bin (.reg R.p) .add (.lit 14010000)) .add (.reg R.tag))) ::
  .jump Label.lookup.bytes ::
  .label Label.fallback.bytes :: fallback

def composite : Cursor :=
  .scalar (.assign R.p (.reg R.a)) ::
  .branch ⟨.reg R.a, .ge, .reg R.b⟩ Label.splitBucket.bytes ::
  .scalar (.assign R.p (.reg R.b)) ::
  .label Label.splitBucket.bytes :: splitBucket

def bucket : Cursor :=
  .scalar (.assign R.p (.bin (.lit 9900) .add (.reg R.tag))) ::
  .branch ⟨.reg R.tag, .eq, .lit 0⟩ Label.lookup.bytes ::
  .branch ⟨.reg R.tag, .ne, .lit 1⟩ Label.composite.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 9⟩ Label.link_node.bytes ::
  .branch ⟨.reg R.a, .ge, .reg R.slots⟩ Label.lookup.bytes ::
  .scalar (.assign R.node (.load (.bin (.lit 75000) .add (.reg R.a)))) ::
  .branch ⟨.reg R.node, .ne, .lit 0⟩ Label.search.bytes ::
  .jump Label.lookup.bytes ::
  .label Label.composite.bytes :: composite

def intern : Cursor :=
  .branch ⟨.reg R.fuel, .eq, .lit 0⟩ Label.reject.bytes ::
  .scalar (.assign R.fuel (.bin (.reg R.fuel) .sub (.lit 1))) ::
  .branch ⟨.reg R.tag, .ne, .lit 4⟩ Label.bucket.bytes ::
  .branch ⟨.load (.reg R.a), .ne, .lit 3⟩ Label.bucket.bytes ::
  .scalar (.assign R.node (.load (.bin (.reg R.a) .add (.lit 2)))) ::
  .scalar (.assign R.sub (.reg R.b)) ::
  .scalar (.assign R.cut (.lit 0)) ::
  .jump Label.rewrite.bytes ::
  .label Label.bucket.bytes :: bucket

def push : Cursor :=
  .scalar (.store (.reg R.k) (.lit 0)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.intern.bytes :: intern

def with_result_type : Cursor :=
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 1))) ::
  .scalar (.assign R.p (.load (.reg R.sp))) ::
  .scalar (.assign R.node (.load (.bin (.reg R.p) .add (.lit 2)))) ::
  .scalar (.assign R.sub (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .scalar (.assign R.cut (.lit 0)) ::
  .scalar (.store (.reg R.k) (.lit 0)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.rewrite.bytes ::
  .label Label.push.bytes :: push

def app : Cursor :=
  .branch ⟨.reg R.sp, .lt, .bin (.reg R.floor) .add (.lit 4)⟩ Label.reject.bytes ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .sub (.lit 4))) ::
  .scalar (.assign R.p (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 2⟩ Label.reject.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .load (.bin (.reg R.sp) .add (.lit 3))⟩ Label.reject.bytes ::
  .scalar (.assign R.tag (.lit 4)) ::
  .scalar (.assign R.a (.load (.reg R.sp))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.sp) .add (.lit 2)))) ::
  .scalar (.store (.reg R.k) (.lit 4)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.with_result_type.bytes :: with_result_type

def with_function_type : Cursor :=
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 1))) ::
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.assign R.a (.load (.bin (.reg R.ctx) .add (.lit 1)))) ::
  .scalar (.assign R.b (.load (.reg R.sp))) ::
  .jump Label.push.bytes ::
  .label Label.app.bytes :: app

def lam : Cursor :=
  .scalar (.assign R.tag (.lit 3)) ::
  .scalar (.store (.reg R.k) (.lit 3)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.with_function_type.bytes :: with_function_type

def pi : Cursor :=
  .scalar (.assign R.tag (.lit 2)) ::
  .scalar (.store (.reg R.k) (.lit 1)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.lam.bytes :: lam

def closeBinder : Cursor :=
  .branch ⟨.reg R.ctx, .eq, .lit 50000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.sp, .ne, .bin (.reg R.floor) .add (.lit 2)⟩ Label.reject.bytes ::
  .scalar (.assign R.ctx (.bin (.reg R.ctx) .sub (.lit 3))) ::
  .scalar (.assign R.floor (.load (.reg R.ctx))) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .sub (.lit 2))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.ctx) .add (.lit 1)))) ::
  .scalar (.assign R.b (.load (.reg R.sp))) ::
  .branch ⟨.reg R.op, .eq, .lit 5⟩ Label.lam.bytes ::
  .scalar (.assign R.p (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 0⟩ Label.reject.bytes ::
  .scalar (.assign R.arg (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .branch ⟨.reg R.arg, .eq, .lit 0⟩ Label.pi.bytes ::
  .branch ⟨.reg R.arg, .ge, .load (.bin (.reg R.ctx) .add (.lit 2))⟩ Label.pi.bytes ::
  .scalar (.assign R.arg (.load (.bin (.reg R.ctx) .add (.lit 2)))) ::
  .label Label.pi.bytes :: pi

def openBinder : Cursor :=
  .branch ⟨.reg R.sp, .lt, .bin (.reg R.floor) .add (.lit 2)⟩ Label.reject.bytes ::
  .branch ⟨.reg R.ctx, .ge, .lit 74576⟩ Label.reject.bytes ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .sub (.lit 2))) ::
  .scalar (.assign R.p (.load (.bin (.reg R.sp) .add (.lit 1)))) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 0⟩ Label.reject.bytes ::
  .scalar (.store (.reg R.ctx) (.reg R.floor)) ::
  .scalar (.store (.bin (.reg R.ctx) .add (.lit 1)) (.load (.reg R.sp))) ::
  .scalar (.store (.bin (.reg R.ctx) .add (.lit 2)) (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .scalar (.assign R.ctx (.bin (.reg R.ctx) .add (.lit 3))) ::
  .scalar (.assign R.floor (.reg R.sp)) ::
  .jump Label.read.bytes ::
  .label Label.closeBinder.bytes :: closeBinder

def globalVar : Cursor :=
  .branch ⟨.reg R.arg, .eq, .lit 0⟩ Label.reject.bytes ::
  .branch ⟨.reg R.arg, .gt, .reg R.globals⟩ Label.reject.bytes ::
  .scalar (.assign R.p (.bin (.bin (.lit 9998) .add (.reg R.arg)) .add (.reg R.arg))) ::
  .scalar (.store (.reg R.sp) (.load (.reg R.p))) ::
  .scalar (.store (.bin (.reg R.sp) .add (.lit 1)) (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 2))) ::
  .jump Label.read.bytes ::
  .label Label.openBinder.bytes :: openBinder

def with_local_type : Cursor :=
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.bin (.bin (.reg R.ctx) .sub (.reg R.arg)) .sub (.reg R.arg)) .sub (.reg R.arg))) ::
  .scalar (.assign R.node (.load (.bin (.reg R.p) .add (.lit 1)))) ::
  .scalar (.assign R.sub (.lit 0)) ::
  .scalar (.assign R.cut (.lit 0)) ::
  .scalar (.assign R.lift (.reg R.arg)) ::
  .scalar (.store (.reg R.k) (.lit 0)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.rewrite.bytes ::
  .label Label.globalVar.bytes :: globalVar

def localVar : Cursor :=
  .branch ⟨.reg R.arg, .eq, .lit 0⟩ Label.reject.bytes ::
  .branch ⟨.reg R.arg, .gt, .lit 8192⟩ Label.reject.bytes ::
  .scalar (.assign R.p (.bin (.bin (.bin (.reg R.ctx) .sub (.reg R.arg)) .sub (.reg R.arg)) .sub (.reg R.arg))) ::
  .branch ⟨.reg R.p, .lt, .lit 50000⟩ Label.reject.bytes ::
  .scalar (.assign R.tag (.lit 1)) ::
  .scalar (.assign R.a (.reg R.arg)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.store (.reg R.k) (.lit 2)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.with_local_type.bytes :: with_local_type

def with_sort : Cursor :=
  .scalar (.store (.reg R.sp) (.reg R.node)) ::
  .scalar (.assign R.sp (.bin (.reg R.sp) .add (.lit 1))) ::
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.reg R.arg)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .jump Label.push.bytes ::
  .label Label.localVar.bytes :: localVar

def univ : Cursor :=
  .branch ⟨.reg R.arg, .gt, .lit 31⟩ Label.reject.bytes ::
  .scalar (.assign R.tag (.lit 0)) ::
  .scalar (.assign R.a (.reg R.arg)) ::
  .scalar (.assign R.b (.lit 0)) ::
  .scalar (.assign R.arg (.bin (.reg R.arg) .add (.lit 1))) ::
  .scalar (.store (.reg R.k) (.lit 1)) ::
  .scalar (.assign R.k (.bin (.reg R.k) .add (.lit 1))) ::
  .jump Label.intern.bytes ::
  .label Label.with_sort.bytes :: with_sort

def next_index : Cursor :=
  .scalar (.assign R.node (.bin (.reg R.node) .add (.lit 6))) ::
  .branch ⟨.reg R.node, .lt, .reg R.heap⟩ Label.reindex.bytes ::
  .jump Label.cold.bytes ::
  .label Label.univ.bytes :: univ

def reindex : Cursor :=
  .scalar (.assign R.tag (.load (.reg R.node))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.node) .add (.lit 1)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.node) .add (.lit 2)))) ::
  .jump Label.bucket.bytes ::
  .label Label.next_index.bytes :: next_index

def relocate : Cursor :=
  .scalar (.assign R.node (.load (.reg R.p))) ::
  .scalar (.assign R.q (.load (.bin (.reg R.node) .add (.lit 3)))) ::
  .branch ⟨.reg R.q, .lt, .lit 2600000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.q, .ge, .reg R.heap⟩ Label.reject.bytes ::
  .scalar (.store (.reg R.p) (.reg R.q)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.arg⟩ Label.relocate.bytes ::
  .scalar (.store (.lit 9900) (.lit 0)) ::
  .scalar (.store (.lit 9901) (.lit 0)) ::
  .scalar (.assign R.slots (.lit 0)) ::
  .scalar (.assign R.op (.lit 9)) ::
  .scalar (.assign R.node (.lit 2600000)) ::
  .label Label.reindex.bytes :: reindex

def skip_move : Cursor :=
  .scalar (.assign R.node (.bin (.reg R.node) .add (.lit 6))) ::
  .branch ⟨.reg R.node, .lt, .reg R.heap⟩ Label.move.bytes ::
  .scalar (.assign R.heap (.reg R.p)) ::
  .scalar (.store (.lit 9902) (.bin (.reg R.heap) .add (.lit 3600000))) ::
  .scalar (.assign R.p (.lit 10000)) ::
  .label Label.relocate.bytes :: relocate

def moved : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.reg R.p)) ::
  .scalar (.store (.reg R.p) (.reg R.tag)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.reg R.a)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 2)) (.reg R.b)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 5)) (.load (.bin (.reg R.node) .add (.lit 5)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .label Label.skip_move.bytes :: skip_move

def move : Cursor :=
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 3)), .eq, .lit 0⟩ Label.skip_move.bytes ::
  .scalar (.assign R.tag (.load (.reg R.node))) ::
  .scalar (.assign R.a (.load (.bin (.reg R.node) .add (.lit 1)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.node) .add (.lit 2)))) ::
  .branch ⟨.reg R.tag, .lt, .lit 2⟩ Label.moved.bytes ::
  .scalar (.assign R.a (.load (.bin (.reg R.a) .add (.lit 3)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.b) .add (.lit 3)))) ::
  .branch ⟨.reg R.a, .lt, .lit 2600000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.b, .lt, .lit 2600000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.a, .ge, .reg R.p⟩ Label.reject.bytes ::
  .branch ⟨.reg R.b, .ge, .reg R.p⟩ Label.reject.bytes ::
  .label Label.moved.bytes :: moved

def older : Cursor :=
  .branch ⟨.reg R.node, .gt, .lit 2600000⟩ Label.trace.bytes ::
  .scalar (.assign R.p (.lit 2600000)) ::
  .label Label.move.bytes :: move

def trace : Cursor :=
  .scalar (.assign R.node (.bin (.reg R.node) .sub (.lit 6))) ::
  .branch ⟨.load (.bin (.reg R.node) .add (.lit 3)), .eq, .lit 0⟩ Label.older.bytes ::
  .branch ⟨.load (.reg R.node), .lt, .lit 2⟩ Label.older.bytes ::
  .scalar (.assign R.a (.load (.bin (.reg R.node) .add (.lit 1)))) ::
  .scalar (.assign R.b (.load (.bin (.reg R.node) .add (.lit 2)))) ::
  .scalar (.store (.bin (.reg R.a) .add (.lit 3)) (.lit 1)) ::
  .scalar (.store (.bin (.reg R.b) .add (.lit 3)) (.lit 1)) ::
  .label Label.older.bytes :: older

def roots : Cursor :=
  .scalar (.assign R.node (.load (.reg R.p))) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.lit 1)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.arg⟩ Label.roots.bytes ::
  .scalar (.assign R.node (.reg R.heap)) ::
  .label Label.trace.bytes :: trace

def unmark : Cursor :=
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.lit 0)) ::
  .scalar (.assign R.node (.bin (.reg R.node) .add (.lit 6))) ::
  .branch ⟨.reg R.node, .lt, .reg R.heap⟩ Label.unmark.bytes ::
  .scalar (.assign R.p (.lit 10000)) ::
  .scalar (.assign R.arg (.bin (.bin (.lit 10000) .add (.reg R.globals)) .add (.reg R.globals))) ::
  .label Label.roots.bytes :: roots

def sweep : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.heap) .sub (.lit 2600000))) ::
  .branch ⟨.reg R.fuel, .lt, .reg R.p⟩ Label.reject.bytes ::
  .scalar (.assign R.fuel (.bin (.reg R.fuel) .sub (.reg R.p))) ::
  .scalar (.assign R.node (.lit 2600000)) ::
  .label Label.unmark.bytes :: unmark

def boundary : Cursor :=
  .branch ⟨.reg R.heap, .lt, .load (.lit 9902)⟩ Label.read.bytes ::
  .branch ⟨.reg R.pc, .eq, .reg R.endPC⟩ Label.read.bytes ::
  sweep

def compare : Cursor :=
  .branch ⟨.load (.bin (.reg R.sp) .sub (.lit 4)), .ne, .load (.bin (.reg R.sp) .sub (.lit 1))⟩ Label.reject.bytes ::
  .scalar (.assign R.p (.bin (.bin (.lit 10000) .add (.reg R.globals)) .add (.reg R.globals))) ::
  .scalar (.store (.reg R.p) (.load (.bin (.reg R.sp) .sub (.lit 2)))) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.load (.bin (.reg R.sp) .sub (.lit 4)))) ::
  .scalar (.assign R.globals (.bin (.reg R.globals) .add (.lit 1))) ::
  .scalar (.assign R.sp (.reg R.floor)) ::
  boundary

def commit : Cursor :=
  .branch ⟨.reg R.ctx, .ne, .lit 50000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.sp, .ne, .lit 100004⟩ Label.reject.bytes ::
  .branch ⟨.reg R.globals, .ge, .lit 16384⟩ Label.reject.bytes ::
  .scalar (.assign R.p (.load (.bin (.reg R.sp) .sub (.lit 3)))) ::
  .branch ⟨.load (.reg R.p), .ne, .lit 0⟩ Label.reject.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 7⟩ Label.compare.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 0⟩ Label.reject.bytes ::
  .label Label.compare.bytes :: compare

def dispatch : Cursor :=
  .branch ⟨.reg R.op, .eq, .lit 0⟩ Label.univ.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 1⟩ Label.localVar.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 2⟩ Label.globalVar.bytes ::
  .branch ⟨.reg R.arg, .ne, .lit 0⟩ Label.reject.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 3⟩ Label.openBinder.bytes ::
  .branch ⟨.reg R.op, .le, .lit 5⟩ Label.closeBinder.bytes ::
  .branch ⟨.reg R.op, .eq, .lit 6⟩ Label.app.bytes ::
  .branch ⟨.reg R.op, .gt, .lit 8⟩ Label.reject.bytes ::
  commit

def read : Cursor :=
  .branch ⟨.reg R.k, .ne, .lit 1600000⟩ Label.reject.bytes ::
  .branch ⟨.reg R.pc, .eq, .reg R.endPC⟩ Label.finish.bytes ::
  .branch ⟨.reg R.sp, .gt, .lit 524282⟩ Label.reject.bytes ::
  .scalar (.assign R.op (.load (.reg R.pc))) ::
  .scalar (.assign R.arg (.load (.bin (.reg R.pc) .add (.lit 1)))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 2))) ::
  dispatch

def clear_memo : Cursor :=
  .scalar (.store (.reg R.p) (.lit 0)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 6))) ::
  .branch ⟨.reg R.p, .lt, .lit 2598404⟩ Label.clear_memo.bytes ::
  .label Label.read.bytes :: read

def cold : Cursor :=
  .scalar (.assign R.p (.lit 2500100)) ::
  .label Label.clear_memo.bytes :: clear_memo

def frame : Cursor :=
  .scalar (.assign R.endPC (.bin (.bin (.bin (.load (.reg R.pc)) .add (.load (.reg R.pc))) .add (.reg R.pc)) .add (.lit 1))) ::
  .scalar (.assign R.pc (.bin (.reg R.pc) .add (.lit 1))) ::
  .scalar (.assign R.sp (.lit 100000)) ::
  .scalar (.assign R.floor (.reg R.sp)) ::
  .scalar (.assign R.ctx (.lit 50000)) ::
  .scalar (.assign R.heap (.lit 2600000)) ::
  .scalar (.store (.lit 9902) (.lit 9800000)) ::
  .scalar (.assign R.k (.lit 1600000)) ::
  .scalar (.store (.lit 9900) (.lit 0)) ::
  .scalar (.store (.lit 9901) (.lit 0)) ::
  .scalar (.assign R.slots (.lit 0)) ::
  .label Label.cold.bytes :: cold

def small : Cursor :=
  .branch ⟨.load (.reg R.pc), .gt, .lit 131072⟩ Label.reject.bytes ::
  .label Label.frame.bytes :: frame

def entry : Cursor :=
  .scalar (.assign R.globals (.lit 0)) ::
  .scalar (.assign R.lift (.lit 0)) ::
  .scalar (.assign R.pc (.lit 524288)) ::
  .scalar (.assign R.fuel (.lit 48000000)) ::
  .branch ⟨.load (.lit 524284), .ne, .lit 524288⟩ Label.small.bytes ::
  .branch ⟨.load (.reg R.pc), .gt, .lit 524288⟩ Label.reject.bytes ::
  .scalar (.assign R.fuel (.lit 192000000)) ::
  .jump Label.frame.bytes ::
  .label Label.small.bytes :: small

end B

def Label.cursor : Label → Cursor
  | .small => B.small
  | .frame => B.frame
  | .cold => B.cold
  | .clear_memo => B.clear_memo
  | .read => B.read
  | .compare => B.compare
  | .unmark => B.unmark
  | .roots => B.roots
  | .trace => B.trace
  | .older => B.older
  | .move => B.move
  | .moved => B.moved
  | .skip_move => B.skip_move
  | .relocate => B.relocate
  | .reindex => B.reindex
  | .next_index => B.next_index
  | .univ => B.univ
  | .with_sort => B.with_sort
  | .localVar => B.localVar
  | .with_local_type => B.with_local_type
  | .globalVar => B.globalVar
  | .openBinder => B.openBinder
  | .closeBinder => B.closeBinder
  | .pi => B.pi
  | .lam => B.lam
  | .with_function_type => B.with_function_type
  | .app => B.app
  | .with_result_type => B.with_result_type
  | .push => B.push
  | .intern => B.intern
  | .bucket => B.bucket
  | .composite => B.composite
  | .splitBucket => B.splitBucket
  | .fallback => B.fallback
  | .lookup => B.lookup
  | .search => B.search
  | .next => B.next
  | .allocate => B.allocate
  | .link_node => B.link_node
  | .free_start => B.free_start
  | .max_index => B.max_index
  | .free_index => B.free_index
  | .found => B.found
  | .rewrite => B.rewrite
  | .below128 => B.below128
  | .below64 => B.below64
  | .below32 => B.below32
  | .below16 => B.below16
  | .below8 => B.below8
  | .below4 => B.below4
  | .below2 => B.below2
  | .below1 => B.below1
  | .miss => B.miss
  | .var => B.var
  | .substitute => B.substitute
  | .insert => B.insert
  | .left_done => B.left_done
  | .right => B.right
  | .right_done => B.right_done
  | .result => B.result
  | .remember => B.remember
  | .finish => B.finish
  | .reject => B.reject
  | .halt => B.halt

def Label.index : Label → Nat
  | .small => 8
  | .frame => 10
  | .cold => 22
  | .clear_memo => 24
  | .read => 28
  | .compare => 50
  | .unmark => 63
  | .roots => 69
  | .trace => 75
  | .older => 83
  | .move => 86
  | .moved => 98
  | .skip_move => 105
  | .relocate => 111
  | .reindex => 124
  | .next_index => 129
  | .univ => 133
  | .with_sort => 142
  | .localVar => 149
  | .with_local_type => 160
  | .globalVar => 171
  | .openBinder => 179
  | .closeBinder => 191
  | .pi => 206
  | .lam => 211
  | .with_function_type => 216
  | .app => 223
  | .with_result_type => 235
  | .push => 245
  | .intern => 249
  | .bucket => 258
  | .composite => 267
  | .splitBucket => 271
  | .fallback => 275
  | .lookup => 277
  | .search => 280
  | .next => 285
  | .allocate => 290
  | .link_node => 297
  | .free_start => 308
  | .max_index => 317
  | .free_index => 320
  | .found => 322
  | .rewrite => 327
  | .below128 => 336
  | .below64 => 339
  | .below32 => 342
  | .below16 => 345
  | .below8 => 348
  | .below4 => 351
  | .below2 => 354
  | .below1 => 357
  | .miss => 365
  | .var => 383
  | .substitute => 389
  | .insert => 393
  | .left_done => 400
  | .right => 407
  | .right_done => 413
  | .result => 419
  | .remember => 433
  | .finish => 442
  | .reject => 449
  | .halt => 452

/-- No assumption about a jump table. Each target occurs in the original
program with exactly this spelling and exactly this remaining code. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.TermGuest
