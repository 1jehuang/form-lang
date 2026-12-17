import FormLang.Stage2.NamedControlRun

/-!
# Slot 16, resolved source of `bootstrap/module.form`

Each cursor is a suffix of the actual entry code. The label offsets count
source commands, including labels. `ModuleGuestSource` binds the complete
listing, including register order and branch targets, to the shipped file.
-/
namespace FormLang.Stage2.ModuleGuest
open NamedControl

abbrev St := NamedScalar.State 23
abbrev Code := List (Cmd 23)
abbrev Cursor := Code

namespace R
abbrev p : Fin 23 := 0
abbrev «end» : Fin 23 := 1
abbrev root : Fin 23 := 2
abbrev line : Fin 23 := 3
abbrev stop : Fin 23 := 4
abbrev ch : Fin 23 := 5
abbrev key : Fin 23 := 6
abbrev kind : Fin 23 := 7
abbrev mode : Fin 23 := 8
abbrev out : Fin 23 := 9
abbrev names : Fin 23 := 10
abbrev terms : Fin 23 := 11
abbrev heap : Fin 23 := 12
abbrev name : Fin 23 := 13
abbrev node : Fin 23 := 14
abbrev link : Fin 23 := 15
abbrev start : Fin 23 := 16
abbrev target : Fin 23 := 17
abbrev «split» : Fin 23 := 18
abbrev proof : Fin 23 := 19
abbrev arg : Fin 23 := 20
abbrev «uses» : Fin 23 := 21
abbrev cut : Fin 23 := 22
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "p", octets% "end", octets% "root", octets% "line",
   octets% "stop", octets% "ch", octets% "key", octets% "kind",
   octets% "mode", octets% "out", octets% "names", octets% "terms",
   octets% "heap", octets% "name", octets% "node", octets% "link",
   octets% "start", octets% "target", octets% "split", octets% "proof",
   octets% "arg", octets% "uses", octets% "cut"]

inductive Label where
  | init | span | advance | boundary | «begin» | row
  | scan | first | keyword | letter | accumulate | long_word
  | dispatch | body | sys | «next» | section_done | declaration
  | program | copy_program | copy_code | imported | «local» | header
  | declare | name_space | read_name | identifier | lookup | sibling
  | allocate | child | name_done | separator | punctuation | statement_space
  | statement | «by» | marker | rule_space | rule | «term»
  | term_name | copy_name | copy_term | copy_char | affine | logic
  | trim | job | job_name | uses_start | proof_space | «prefix»
  | dependency | premise | goal | copy_goal | introduce | tactics
  | payload | finish | emit_names | emit_text | publish | missing_name
  | invalid | bad_import | duplicate | bad_use | bounds | halt

def Label.bytes : Label → NamedParse.Bytes
  | .init => octets% "init"
  | .span => octets% "span"
  | .advance => octets% "advance"
  | .boundary => octets% "boundary"
  | .«begin» => octets% "begin"
  | .row => octets% "row"
  | .scan => octets% "scan"
  | .first => octets% "first"
  | .keyword => octets% "keyword"
  | .letter => octets% "letter"
  | .accumulate => octets% "accumulate"
  | .long_word => octets% "long_word"
  | .dispatch => octets% "dispatch"
  | .body => octets% "body"
  | .sys => octets% "sys"
  | .«next» => octets% "next"
  | .section_done => octets% "section_done"
  | .declaration => octets% "declaration"
  | .program => octets% "program"
  | .copy_program => octets% "copy_program"
  | .copy_code => octets% "copy_code"
  | .imported => octets% "imported"
  | .«local» => octets% "local"
  | .header => octets% "header"
  | .declare => octets% "declare"
  | .name_space => octets% "name_space"
  | .read_name => octets% "read_name"
  | .identifier => octets% "identifier"
  | .lookup => octets% "lookup"
  | .sibling => octets% "sibling"
  | .allocate => octets% "allocate"
  | .child => octets% "child"
  | .name_done => octets% "name_done"
  | .separator => octets% "separator"
  | .punctuation => octets% "punctuation"
  | .statement_space => octets% "statement_space"
  | .statement => octets% "statement"
  | .«by» => octets% "by"
  | .marker => octets% "marker"
  | .rule_space => octets% "rule_space"
  | .rule => octets% "rule"
  | .«term» => octets% "term"
  | .term_name => octets% "term_name"
  | .copy_name => octets% "copy_name"
  | .copy_term => octets% "copy_term"
  | .copy_char => octets% "copy_char"
  | .affine => octets% "affine"
  | .logic => octets% "logic"
  | .trim => octets% "trim"
  | .job => octets% "job"
  | .job_name => octets% "job_name"
  | .uses_start => octets% "uses_start"
  | .proof_space => octets% "proof_space"
  | .«prefix» => octets% "prefix"
  | .dependency => octets% "dependency"
  | .premise => octets% "premise"
  | .goal => octets% "goal"
  | .copy_goal => octets% "copy_goal"
  | .introduce => octets% "introduce"
  | .tactics => octets% "tactics"
  | .payload => octets% "payload"
  | .finish => octets% "finish"
  | .emit_names => octets% "emit_names"
  | .emit_text => octets% "emit_text"
  | .publish => octets% "publish"
  | .missing_name => octets% "missing_name"
  | .invalid => octets% "invalid"
  | .bad_import => octets% "bad_import"
  | .duplicate => octets% "duplicate"
  | .bad_use => octets% "bad_use"
  | .bounds => octets% "bounds"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def bounds : Cursor :=
  .label Label.halt.bytes :: halt

def bad_use : Cursor :=
  .scalar (.store (.lit 524286) (.lit 4)) ::
  .label Label.bounds.bytes :: bounds

def duplicate : Cursor :=
  .scalar (.store (.lit 524286) (.lit 3)) ::
  .jump Label.halt.bytes ::
  .label Label.bad_use.bytes :: bad_use

def bad_import : Cursor :=
  .scalar (.store (.lit 524286) (.lit 2)) ::
  .jump Label.halt.bytes ::
  .label Label.duplicate.bytes :: duplicate

def invalid : Cursor :=
  .scalar (.store (.lit 524286) (.lit 1)) ::
  .jump Label.halt.bytes ::
  .label Label.bad_import.bytes :: bad_import

def missing_name : Cursor :=
  .branch ⟨.reg R.arg, .ne, .lit 0⟩ Label.bad_use.bytes ::
  .label Label.invalid.bytes :: invalid

def publish : Cursor :=
  .scalar (.store (.lit 524286) (.lit 0)) ::
  .scalar (.store (.lit 524287) (.bin (.reg R.out) .sub (.lit 1048576))) ::
  .jump Label.halt.bytes ::
  .label Label.missing_name.bytes :: missing_name

def text_end : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.publish.bytes :: publish

def emit_text : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.terms⟩ Label.emit_text.bytes ::
  text_end

def names_end : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.lit 2900000)) ::
  .label Label.emit_text.bytes :: emit_text

def emit_names : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.names⟩ Label.emit_names.bytes ::
  names_end

def finish : Cursor :=
  .branch ⟨.reg R.names, .eq, .lit 2100000⟩ Label.publish.bytes ::
  .branch ⟨.bin (.bin (.bin (.bin (.bin (.reg R.out) .add (.reg R.names)) .sub (.lit 2100000)) .add (.reg R.terms)) .sub (.lit 2900000)) .add (.lit 3), .gt, .lit 2097152⟩ Label.bounds.bytes ::
  .scalar (.store (.reg R.out) (.lit 3)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.lit 2100000)) ::
  .label Label.emit_names.bytes :: emit_names

def payload_end : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .jump Label.«next».bytes ::
  .label Label.finish.bytes :: finish

def payload : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.stop⟩ Label.payload.bytes ::
  payload_end

def tactics : Cursor :=
  .scalar (.assign R.p (.reg R.proof)) ::
  .label Label.payload.bytes :: payload

def introduce : Cursor :=
  .branch ⟨.reg R.«uses», .eq, .lit 0⟩ Label.tactics.bytes ::
  .scalar (.store (.reg R.out) (.lit 105)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 110)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 116)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 114)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 4)) (.lit 111)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 5)) (.lit 59)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 6))) ::
  .scalar (.assign R.«uses» (.bin (.reg R.«uses») .sub (.lit 1))) ::
  .jump Label.introduce.bytes ::
  .label Label.tactics.bytes :: tactics

def goal_end : Cursor :=
  .scalar (.store (.reg R.out) (.lit 10)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.introduce.bytes :: introduce

def copy_goal : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.«split»⟩ Label.copy_goal.bytes ::
  goal_end

def goal : Cursor :=
  .scalar (.store (.bin (.reg R.name) .add (.lit 4)) (.reg R.target)) ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 5)) (.reg R.«split»)) ::
  .scalar (.assign R.link (.bin (.reg R.«uses») .add (.reg R.«uses»))) ::
  .scalar (.assign R.link (.bin (.bin (.reg R.link) .add (.reg R.link)) .add (.reg R.link))) ::
  .scalar (.assign R.link (.bin (.bin (.bin (.bin (.bin (.bin (.reg R.out) .add (.reg R.link)) .add (.reg R.«split»)) .sub (.reg R.target)) .add (.reg R.stop)) .sub (.reg R.proof)) .add (.lit 1))) ::
  .branch ⟨.reg R.link, .gt, .bin (.load (.lit 5005)) .add (.lit 262144)⟩ Label.bounds.bytes ::
  .branch ⟨.reg R.link, .ge, .lit 2097152⟩ Label.bounds.bytes ::
  .scalar (.assign R.p (.reg R.target)) ::
  .label Label.copy_goal.bytes :: copy_goal

def premise_end : Cursor :=
  .scalar (.store (.reg R.out) (.lit 41)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 1)) (.lit 32)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 2)) (.lit 45)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 3)) (.lit 62)) ::
  .scalar (.store (.bin (.reg R.out) .add (.lit 4)) (.lit 32)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 5))) ::
  .scalar (.assign R.«uses» (.bin (.reg R.«uses») .add (.lit 1))) ::
  .branch ⟨.reg R.«uses», .ge, .lit 8192⟩ Label.bounds.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.proof_space.bytes ::
  .label Label.goal.bytes :: goal

def premise : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.start))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .branch ⟨.reg R.start, .lt, .reg R.link⟩ Label.premise.bytes ::
  premise_end

def resolve : Cursor :=
  .scalar (.assign R.start (.load (.bin (.reg R.node) .add (.lit 4)))) ::
  .branch ⟨.reg R.start, .eq, .lit 0⟩ Label.bad_use.bytes ::
  .scalar (.assign R.link (.load (.bin (.reg R.node) .add (.lit 5)))) ::
  .scalar (.assign R.cut (.bin (.bin (.reg R.cut) .add (.reg R.link)) .sub (.reg R.start))) ::
  .branch ⟨.reg R.cut, .gt, .lit 131072⟩ Label.bounds.bytes ::
  .branch ⟨.bin (.bin (.bin (.reg R.out) .add (.reg R.link)) .sub (.reg R.start)) .add (.lit 6), .gt, .lit 2097152⟩ Label.bounds.bytes ::
  .scalar (.store (.reg R.out) (.lit 40)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .label Label.premise.bytes :: premise

def dependency : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 59⟩ Label.bad_use.bytes ::
  resolve

def «prefix» : Cursor :=
  .scalar (.assign R.proof (.reg R.p)) ::
  .branch ⟨.bin (.reg R.p) .add (.lit 3), .ge, .reg R.stop⟩ Label.goal.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 117⟩ Label.goal.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 115⟩ Label.goal.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .ne, .lit 101⟩ Label.goal.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 3)), .gt, .lit 32⟩ Label.goal.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 3))) ::
  .scalar (.assign R.arg (.lit 1)) ::
  .jump Label.name_space.bytes ::
  .label Label.dependency.bytes :: dependency

def proof_space : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.invalid.bytes ::
  .branch ⟨.load (.reg R.p), .gt, .lit 32⟩ Label.«prefix».bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.proof_space.bytes ::
  .label Label.«prefix».bytes :: «prefix»

def uses_start : Cursor :=
  .scalar (.assign R.«uses» (.lit 0)) ::
  .scalar (.assign R.cut (.bin (.reg R.«split») .sub (.reg R.target))) ::
  .scalar (.store (.lit 5005) (.reg R.out)) ::
  .scalar (.assign R.p (.reg R.proof)) ::
  .label Label.proof_space.bytes :: proof_space

def job_nul : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .branch ⟨.reg R.kind, .eq, .lit 4⟩ Label.uses_start.bytes ::
  .scalar (.assign R.p (.reg R.line)) ::
  .jump Label.payload.bytes ::
  .label Label.uses_start.bytes :: uses_start

def job_name : Cursor :=
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .load (.lit 5004)⟩ Label.job_name.bytes ::
  job_nul

def job : Cursor :=
  .branch ⟨.reg R.mode, .eq, .lit 1⟩ Label.bad_import.bytes ::
  .branch ⟨.bin (.bin (.bin (.bin (.bin (.reg R.out) .add (.reg R.stop)) .sub (.reg R.line)) .add (.load (.lit 5004))) .sub (.load (.lit 5003))) .add (.lit 3), .gt, .lit 2097152⟩ Label.bounds.bytes ::
  .scalar (.store (.reg R.out) (.reg R.kind)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.assign R.p (.load (.lit 5003))) ::
  .label Label.job_name.bytes :: job_name

def trim : Cursor :=
  .branch ⟨.reg R.«split», .le, .reg R.target⟩ Label.invalid.bytes ::
  .branch ⟨.load (.bin (.reg R.«split») .sub (.lit 1)), .gt, .lit 32⟩ Label.job.bytes ::
  .scalar (.assign R.«split» (.bin (.reg R.«split») .sub (.lit 1))) ::
  .jump Label.trim.bytes ::
  .label Label.job.bytes :: job

def logic : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.invalid.bytes ::
  .scalar (.assign R.kind (.lit 4)) ::
  .scalar (.assign R.proof (.reg R.p)) ::
  .label Label.trim.bytes :: trim

def affine_end : Cursor :=
  .branch ⟨.reg R.p, .ne, .reg R.stop⟩ Label.invalid.bytes ::
  .scalar (.assign R.kind (.lit 5)) ::
  .jump Label.job.bytes ::
  .label Label.logic.bytes :: logic

def affine : Cursor :=
  affine_end

def copy_char : Cursor :=
  .scalar (.store (.reg R.terms) (.load (.reg R.p))) ::
  .scalar (.assign R.terms (.bin (.reg R.terms) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.stop⟩ Label.copy_term.bytes ::
  .jump Label.«next».bytes ::
  .label Label.affine.bytes :: affine

def copy_term : Cursor :=
  .branch ⟨.reg R.mode, .ne, .lit 1⟩ Label.copy_char.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 64⟩ Label.bad_import.bytes ::
  .label Label.copy_char.bytes :: copy_char

def term_text : Cursor :=
  .scalar (.assign R.p (.reg R.line)) ::
  .label Label.copy_term.bytes :: copy_term

def copy_name : Cursor :=
  .scalar (.store (.reg R.names) (.load (.reg R.p))) ::
  .scalar (.assign R.names (.bin (.reg R.names) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .load (.lit 5004)⟩ Label.copy_name.bytes ::
  term_text

def term_name : Cursor :=
  .scalar (.assign R.p (.load (.lit 5003))) ::
  .label Label.copy_name.bytes :: copy_name

def «term» : Cursor :=
  .branch ⟨.reg R.names, .eq, .lit 2100000⟩ Label.term_name.bytes ::
  .scalar (.store (.reg R.names) (.lit 10)) ::
  .scalar (.assign R.names (.bin (.reg R.names) .add (.lit 1))) ::
  .scalar (.store (.reg R.terms) (.lit 10)) ::
  .scalar (.assign R.terms (.bin (.reg R.terms) .add (.lit 1))) ::
  .label Label.term_name.bytes :: term_name

def rule : Cursor :=
  .branch ⟨.reg R.key, .eq, .lit 244939117⟩ Label.«term».bytes ::
  .branch ⟨.reg R.key, .eq, .lit 3360490682213⟩ Label.affine.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 29225514211⟩ Label.logic.bytes ::
  .scalar (.assign R.p (.reg R.«split»)) ::
  .jump Label.«by».bytes ::
  .label Label.«term».bytes :: «term»

def rule_space : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.invalid.bytes ::
  .branch ⟨.load (.reg R.p), .le, .lit 32⟩ Label.rule_space.bytes ::
  .jump Label.keyword.bytes ::
  .label Label.rule.bytes :: rule

def marker : Cursor :=
  .scalar (.assign R.«split» (.reg R.p)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 2))) ::
  .label Label.rule_space.bytes :: rule_space

def «by» : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.bin (.reg R.p) .add (.lit 3), .ge, .reg R.stop⟩ Label.invalid.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 98⟩ Label.«by».bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 1)), .ne, .lit 121⟩ Label.«by».bytes ::
  .branch ⟨.load (.bin (.reg R.p) .add (.lit 2)), .gt, .lit 32⟩ Label.«by».bytes ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .le, .lit 32⟩ Label.marker.bytes ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .ne, .lit 41⟩ Label.«by».bytes ::
  .label Label.marker.bytes :: marker

def statement : Cursor :=
  .scalar (.assign R.target (.reg R.p)) ::
  .label Label.«by».bytes :: «by»

def statement_space : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.invalid.bytes ::
  .branch ⟨.load (.reg R.p), .gt, .lit 32⟩ Label.statement.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.statement_space.bytes ::
  .label Label.statement.bytes :: statement

def classify : Cursor :=
  .branch ⟨.reg R.kind, .eq, .lit 3⟩ Label.«term».bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .label Label.statement_space.bytes :: statement_space

def fresh : Cursor :=
  .scalar (.assign R.name (.reg R.node)) ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 3)), .ne, .lit 0⟩ Label.duplicate.bytes ::
  .scalar (.store (.bin (.reg R.name) .add (.lit 3)) (.lit 1)) ::
  .scalar (.store (.lit 5003) (.reg R.start)) ::
  .scalar (.store (.lit 5004) (.reg R.link)) ::
  .scalar (.store (.lit 524285) (.bin (.load (.lit 524285)) .add (.lit 1))) ::
  classify

def punctuation : Cursor :=
  .branch ⟨.reg R.arg, .ne, .lit 0⟩ Label.dependency.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 58⟩ Label.invalid.bytes ::
  fresh

def separator : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.missing_name.bytes ::
  .branch ⟨.load (.reg R.p), .gt, .lit 32⟩ Label.punctuation.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.separator.bytes ::
  .label Label.punctuation.bytes :: punctuation

def name_ok : Cursor :=
  .scalar (.assign R.link (.reg R.p)) ::
  .label Label.separator.bytes :: separator

def name_done : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.start⟩ Label.missing_name.bytes ::
  name_ok

def child : Cursor :=
  .scalar (.assign R.link (.bin (.reg R.node) .add (.lit 2))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.identifier.bytes ::
  .label Label.name_done.bytes :: name_done

def allocate : Cursor :=
  .scalar (.assign R.node (.reg R.heap)) ::
  .scalar (.assign R.heap (.bin (.reg R.heap) .add (.lit 6))) ::
  .scalar (.store (.reg R.link) (.reg R.node)) ::
  .scalar (.store (.reg R.node) (.reg R.ch)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 1)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 3)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.node) .add (.lit 4)) (.lit 0)) ::
  .label Label.child.bytes :: child

def sibling : Cursor :=
  .branch ⟨.reg R.node, .eq, .lit 0⟩ Label.allocate.bytes ::
  .branch ⟨.load (.reg R.node), .eq, .reg R.ch⟩ Label.child.bytes ::
  .scalar (.assign R.link (.bin (.reg R.node) .add (.lit 1))) ::
  .scalar (.assign R.node (.load (.reg R.link))) ::
  .jump Label.sibling.bytes ::
  .label Label.allocate.bytes :: allocate

def lookup : Cursor :=
  .scalar (.assign R.node (.load (.reg R.link))) ::
  .label Label.sibling.bytes :: sibling

def identifier : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.stop⟩ Label.name_done.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.lookup.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.name_done.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 57⟩ Label.lookup.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 65⟩ Label.name_done.bytes ::
  .branch ⟨.reg R.ch, .le, .lit 90⟩ Label.lookup.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 97⟩ Label.name_done.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.name_done.bytes ::
  .label Label.lookup.bytes :: lookup

def read_name : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.link (.lit 5000)) ::
  .label Label.identifier.bytes :: identifier

def name_space : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.missing_name.bytes ::
  .branch ⟨.load (.reg R.p), .gt, .lit 32⟩ Label.read_name.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.name_space.bytes ::
  .label Label.read_name.bytes :: read_name

def declare : Cursor :=
  .scalar (.assign R.arg (.lit 0)) ::
  .label Label.name_space.bytes :: name_space

def header : Cursor :=
  .scalar (.assign R.kind (.lit 3)) ::
  .branch ⟨.reg R.key, .eq, .lit 1651430⟩ Label.declare.bytes ::
  .scalar (.assign R.kind (.lit 0)) ::
  .label Label.declare.bytes :: declare

def «local» : Cursor :=
  .scalar (.assign R.line (.load (.lit 5002))) ::
  .scalar (.assign R.mode (.lit 2)) ::
  .jump Label.row.bytes ::
  .label Label.header.bytes :: header

def imported : Cursor :=
  .scalar (.store (.reg R.out) (.lit 0)) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .scalar (.store (.lit 5002) (.reg R.line)) ::
  .scalar (.assign R.line (.load (.lit 5006))) ::
  .scalar (.assign R.mode (.lit 1)) ::
  .jump Label.row.bytes ::
  .label Label.«local».bytes :: «local»

def copy_code : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.cut⟩ Label.imported.bytes ::
  .scalar (.store (.reg R.out) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.out (.bin (.reg R.out) .add (.lit 1))) ::
  .jump Label.copy_code.bytes ::
  .label Label.imported.bytes :: imported

def copy_program : Cursor :=
  .scalar (.store (.lit 1048576) (.reg R.kind)) ::
  .scalar (.assign R.out (.lit 1048577)) ::
  .scalar (.assign R.p (.reg R.root)) ::
  .label Label.copy_code.bytes :: copy_code

def program : Cursor :=
  .branch ⟨.reg R.cut, .eq, .reg R.root⟩ Label.copy_program.bytes ::
  .branch ⟨.load (.lit 5001), .eq, .lit 0⟩ Label.invalid.bytes ::
  .label Label.copy_program.bytes :: copy_program

def declaration : Cursor :=
  .branch ⟨.reg R.mode, .ne, .lit 0⟩ Label.header.bytes ::
  .scalar (.assign R.cut (.reg R.line)) ::
  .branch ⟨.reg R.cut, .eq, .reg R.root⟩ Label.program.bytes ::
  .scalar (.assign R.cut (.bin (.reg R.cut) .sub (.lit 1))) ::
  .label Label.program.bytes :: program

def section_done : Cursor :=
  .branch ⟨.reg R.mode, .eq, .lit 1⟩ Label.«local».bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 2⟩ Label.finish.bytes ::
  .scalar (.assign R.cut (.reg R.«end»)) ::
  .jump Label.program.bytes ::
  .label Label.declaration.bytes :: declaration

def line_done : Cursor :=
  .scalar (.assign R.line (.reg R.stop)) ::
  .branch ⟨.load (.reg R.line), .eq, .lit 0⟩ Label.section_done.bytes ::
  .scalar (.assign R.line (.bin (.reg R.line) .add (.lit 1))) ::
  .jump Label.row.bytes ::
  .label Label.section_done.bytes :: section_done

def «next» : Cursor :=
  line_done

def sys : Cursor :=
  .branch ⟨.reg R.p, .ge, .reg R.stop⟩ Label.«next».bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.ch, .le, .lit 32⟩ Label.sys.bytes ::
  .scalar (.store (.lit 5001) (.lit 1)) ::
  .branch ⟨.reg R.ch, .eq, .lit 65⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 70⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 73⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 76⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 77⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 80⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 82⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 83⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 84⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 87⟩ Label.sys.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.invalid.bytes ::
  .jump Label.sys.bytes ::
  .label Label.«next».bytes :: «next»

def body : Cursor :=
  .branch ⟨.reg R.kind, .eq, .lit 2⟩ Label.«next».bytes ::
  .scalar (.assign R.p (.reg R.line)) ::
  .label Label.sys.bytes :: sys

def first_test : Cursor :=
  .branch ⟨.reg R.start, .ne, .reg R.line⟩ Label.rule.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 1651430⟩ Label.declaration.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 513774154724077⟩ Label.declaration.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 1⟩ Label.bad_import.bytes ::
  .branch ⟨.reg R.mode, .ne, .lit 0⟩ Label.invalid.bytes ::
  .branch ⟨.reg R.line, .ne, .reg R.root⟩ Label.body.bytes ::
  .branch ⟨.reg R.key, .ne, .lit 8271880303297526131⟩ Label.body.bytes ::
  .scalar (.assign R.kind (.lit 2)) ::
  .scalar (.store (.lit 5001) (.lit 1)) ::
  .label Label.body.bytes :: body

def dispatch : Cursor :=
  first_test

def long_word : Cursor :=
  .scalar (.assign R.key (.lit 0)) ::
  .label Label.dispatch.bytes :: dispatch

def accumulate : Cursor :=
  .branch ⟨.reg R.p, .ge, .bin (.reg R.start) .add (.lit 9)⟩ Label.long_word.bytes ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.reg R.key) .add (.reg R.key))) ::
  .scalar (.assign R.key (.bin (.bin (.reg R.key) .add (.reg R.key)) .add (.reg R.ch))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.letter.bytes ::
  .label Label.long_word.bytes :: long_word

def letter : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.stop⟩ Label.dispatch.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .le, .lit 32⟩ Label.dispatch.bytes ::
  .branch ⟨.reg R.ch, .ne, .lit 40⟩ Label.accumulate.bytes ::
  .branch ⟨.reg R.start, .eq, .reg R.line⟩ Label.accumulate.bytes ::
  .branch ⟨.reg R.key, .eq, .lit 244939117⟩ Label.dispatch.bytes ::
  .label Label.accumulate.bytes :: accumulate

def keyword : Cursor :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.key (.lit 0)) ::
  .label Label.letter.bytes :: letter

def first : Cursor :=
  .scalar (.assign R.p (.reg R.line)) ::
  .label Label.keyword.bytes :: keyword

def scan : Cursor :=
  .branch ⟨.load (.reg R.stop), .eq, .lit 0⟩ Label.first.bytes ::
  .branch ⟨.load (.reg R.stop), .eq, .lit 10⟩ Label.first.bytes ::
  .scalar (.assign R.stop (.bin (.reg R.stop) .add (.lit 1))) ::
  .jump Label.scan.bytes ::
  .label Label.first.bytes :: first

def row : Cursor :=
  .branch ⟨.load (.reg R.line), .eq, .lit 0⟩ Label.section_done.bytes ::
  .scalar (.assign R.stop (.reg R.line)) ::
  .label Label.scan.bytes :: scan

def «begin» : Cursor :=
  .branch ⟨.reg R.p, .gt, .bin (.reg R.root) .add (.lit 131072)⟩ Label.halt.bytes ::
  .scalar (.assign R.«end» (.reg R.p)) ::
  .scalar (.assign R.line (.reg R.root)) ::
  .scalar (.assign R.mode (.lit 0)) ::
  .scalar (.assign R.kind (.lit 1)) ::
  .scalar (.store (.lit 5000) (.lit 0)) ::
  .scalar (.store (.lit 5001) (.lit 0)) ::
  .scalar (.assign R.heap (.lit 3700000)) ::
  .scalar (.assign R.names (.lit 2100000)) ::
  .scalar (.assign R.terms (.lit 2900000)) ::
  .label Label.row.bytes :: row

def boundary : Cursor :=
  .branch ⟨.reg R.root, .ne, .lit 0⟩ Label.«begin».bytes ::
  .scalar (.assign R.root (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.advance.bytes ::
  .label Label.«begin».bytes :: «begin»

def advance : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.span.bytes ::
  .label Label.boundary.bytes :: boundary

def span : Cursor :=
  .branch ⟨.reg R.p, .ge, .load (.lit 5007)⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.boundary.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 127⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 32⟩ Label.advance.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 9⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 13⟩ Label.halt.bytes ::
  .label Label.advance.bytes :: advance

def init : Cursor :=
  .scalar (.assign R.p (.load (.lit 5006))) ::
  .scalar (.assign R.root (.lit 0)) ::
  .label Label.span.bytes :: span

def entry : Cursor :=
  .scalar (.store (.lit 524285) (.lit 0)) ::
  .scalar (.store (.lit 524286) (.lit 5)) ::
  .scalar (.store (.lit 524287) (.lit 0)) ::
  .scalar (.store (.lit 5006) (.lit 524288)) ::
  .scalar (.store (.lit 5007) (.lit 655362)) ::
  .branch ⟨.load (.lit 524284), .ne, .lit 524288⟩ Label.init.bytes ::
  .scalar (.store (.lit 5006) (.lit 8500000)) ::
  .scalar (.store (.lit 5007) (.lit 9286434)) ::
  .label Label.init.bytes :: init

end B

def Label.cursor : Label → Cursor
  | .init => B.init
  | .span => B.span
  | .advance => B.advance
  | .boundary => B.boundary
  | .«begin» => B.«begin»
  | .row => B.row
  | .scan => B.scan
  | .first => B.first
  | .keyword => B.keyword
  | .letter => B.letter
  | .accumulate => B.accumulate
  | .long_word => B.long_word
  | .dispatch => B.dispatch
  | .body => B.body
  | .sys => B.sys
  | .«next» => B.«next»
  | .section_done => B.section_done
  | .declaration => B.declaration
  | .program => B.program
  | .copy_program => B.copy_program
  | .copy_code => B.copy_code
  | .imported => B.imported
  | .«local» => B.«local»
  | .header => B.header
  | .declare => B.declare
  | .name_space => B.name_space
  | .read_name => B.read_name
  | .identifier => B.identifier
  | .lookup => B.lookup
  | .sibling => B.sibling
  | .allocate => B.allocate
  | .child => B.child
  | .name_done => B.name_done
  | .separator => B.separator
  | .punctuation => B.punctuation
  | .statement_space => B.statement_space
  | .statement => B.statement
  | .«by» => B.«by»
  | .marker => B.marker
  | .rule_space => B.rule_space
  | .rule => B.rule
  | .«term» => B.«term»
  | .term_name => B.term_name
  | .copy_name => B.copy_name
  | .copy_term => B.copy_term
  | .copy_char => B.copy_char
  | .affine => B.affine
  | .logic => B.logic
  | .trim => B.trim
  | .job => B.job
  | .job_name => B.job_name
  | .uses_start => B.uses_start
  | .proof_space => B.proof_space
  | .«prefix» => B.«prefix»
  | .dependency => B.dependency
  | .premise => B.premise
  | .goal => B.goal
  | .copy_goal => B.copy_goal
  | .introduce => B.introduce
  | .tactics => B.tactics
  | .payload => B.payload
  | .finish => B.finish
  | .emit_names => B.emit_names
  | .emit_text => B.emit_text
  | .publish => B.publish
  | .missing_name => B.missing_name
  | .invalid => B.invalid
  | .bad_import => B.bad_import
  | .duplicate => B.duplicate
  | .bad_use => B.bad_use
  | .bounds => B.bounds
  | .halt => B.halt

def Label.index : Label → Nat
  | .init => 8
  | .span => 11
  | .advance => 19
  | .boundary => 22
  | .«begin» => 26
  | .row => 37
  | .scan => 40
  | .first => 45
  | .keyword => 47
  | .letter => 50
  | .accumulate => 57
  | .long_word => 68
  | .dispatch => 70
  | .body => 80
  | .sys => 83
  | .«next» => 102
  | .section_done => 107
  | .declaration => 112
  | .program => 117
  | .copy_program => 120
  | .copy_code => 124
  | .imported => 130
  | .«local» => 137
  | .header => 141
  | .declare => 145
  | .name_space => 147
  | .read_name => 152
  | .identifier => 155
  | .lookup => 165
  | .sibling => 167
  | .allocate => 173
  | .child => 182
  | .name_done => 186
  | .separator => 189
  | .punctuation => 194
  | .statement_space => 205
  | .statement => 210
  | .«by» => 212
  | .marker => 220
  | .rule_space => 223
  | .rule => 228
  | .«term» => 234
  | .term_name => 240
  | .copy_name => 242
  | .copy_term => 248
  | .copy_char => 251
  | .affine => 257
  | .logic => 261
  | .trim => 265
  | .job => 270
  | .job_name => 276
  | .uses_start => 286
  | .proof_space => 291
  | .«prefix» => 296
  | .dependency => 306
  | .premise => 316
  | .goal => 331
  | .copy_goal => 340
  | .introduce => 347
  | .tactics => 358
  | .payload => 360
  | .finish => 368
  | .emit_names => 374
  | .emit_text => 382
  | .publish => 389
  | .missing_name => 393
  | .invalid => 395
  | .bad_import => 398
  | .duplicate => 401
  | .bad_use => 404
  | .bounds => 406
  | .halt => 407

set_option maxRecDepth 4096 in
/-- No assumption about a jump table. Each target occurs in the original
program with exactly this spelling and exactly this remaining code. -/
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.ModuleGuest
