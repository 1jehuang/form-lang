import FormLang.Stage2.NamedControlRun

/-! The resolved register and command listing of `bootstrap/proofs.form`.
Labels denote source continuations, *not* instruction addresses. A separate
kernel check in `HostedProofSource` binds the entire listing to slot 21. -/
namespace FormLang.Stage2.HostedProof
open NamedControl

abbrev St := NamedScalar.State 22
abbrev Code := List (Cmd 22)

namespace R
abbrev job : Fin 22 := 0
abbrev «end» : Fin 22 := 1
abbrev image : Fin 22 := 2
abbrev size : Fin 22 := 3
abbrev checked : Fin 22 := 4
abbrev base : Fin 22 := 5
abbrev kind : Fin 22 := 6
abbrev names : Fin 22 := 7
abbrev text : Fin 22 := 8
abbrev stop : Fin 22 := 9
abbrev count : Fin 22 := 10
abbrev p : Fin 22 := 11
abbrev ch : Fin 22 := 12
abbrev dst : Fin 22 := 13
abbrev parser : Fin 22 := 14
abbrev src : Fin 22 := 15
abbrev words : Fin 22 := 16
abbrev n : Fin 22 := 17
abbrev goal : Fin 22 := 18
abbrev index : Fin 22 := 19
abbrev start : Fin 22 := 20
abbrev budget : Fin 22 := 21
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "job", octets% "end", octets% "image", octets% "size",
   octets% "checked", octets% "base", octets% "kind", octets% "names",
   octets% "text", octets% "stop", octets% "count", octets% "p",
   octets% "ch", octets% "dst", octets% "parser", octets% "src",
   octets% "words", octets% "n", octets% "goal", octets% "index",
   octets% "start", octets% "budget"]

inductive Label where
  | clear_results | fragments | next_job | name | letter | advance
  | name_end | payload | affine_input | copy_image | copy_text
  | character | parse | term_image | source_header | term_source
  | payload_header | term_payload | invoke | term_frame | action
  | operand | affine_frame | compare | written | assigned | stage | save
  | restore | accepted | logic_suffix | term_suffix | parse_error
  | check_error | report | report_name | scan | found
  | print | next_name | finish | halt

def Label.bytes : Label → NamedParse.Bytes
  | .clear_results => octets% "clear_results"
  | .fragments => octets% "fragments"
  | .next_job => octets% "next_job"
  | .name => octets% "name"
  | .letter => octets% "letter"
  | .advance => octets% "advance"
  | .name_end => octets% "name_end"
  | .payload => octets% "payload"
  | .affine_input => octets% "affine_input"
  | .copy_image => octets% "copy_image"
  | .copy_text => octets% "copy_text"
  | .character => octets% "character"
  | .parse => octets% "parse"
  | .term_image => octets% "term_image"
  | .source_header => octets% "source_header"
  | .term_source => octets% "term_source"
  | .payload_header => octets% "payload_header"
  | .term_payload => octets% "term_payload"
  | .invoke => octets% "invoke"
  | .term_frame => octets% "term_frame"
  | .action => octets% "action"
  | .operand => octets% "operand"
  | .affine_frame => octets% "affine_frame"
  | .compare => octets% "compare"
  | .written => octets% "written"
  | .assigned => octets% "assigned"
  | .stage => octets% "stage"
  | .save => octets% "save"
  | .restore => octets% "restore"
  | .accepted => octets% "accepted"
  | .logic_suffix => octets% "logic_suffix"
  | .term_suffix => octets% "term_suffix"
  | .parse_error => octets% "parse_error"
  | .check_error => octets% "check_error"
  | .report => octets% "report"
  | .report_name => octets% "report_name"
  | .scan => octets% "scan"
  | .found => octets% "found"
  | .print => octets% "print"
  | .next_name => octets% "next_name"
  | .finish => octets% "finish"
  | .halt => octets% "halt"

namespace B

def halt : Code := []

def finish : Code :=
  .branch ⟨(.reg R.checked), .ne, (.load (.lit 12004))⟩ Label.halt.bytes ::
  .scalar (.store (.lit 12007) (.lit 0)) ::
  .scalar (.store (.lit 12006) (.lit 0)) ::
  .scalar (.store (.lit 12005) (.lit 1)) ::
  .label Label.halt.bytes ::
  halt

def next_name : Code :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.p), .lt, (.reg R.text)⟩ Label.report_name.bytes ::
  .branch ⟨(.load (.lit 12006)), .ne, (.lit 0)⟩ Label.halt.bytes ::
  .jump Label.next_job.bytes ::
  .label Label.finish.bytes ::
  finish

def print : Code :=
  .scalar (.store (.lit 9996) (.lit 12100)) ::
  .scalar (.store (.lit 9997) (.lit 8)) ::
  .scalar (.store (.lit 9999) (.lit 2)) ::
  .scalar (.store (.lit 9996) (.reg R.start)) ::
  .scalar (.store (.lit 9997) (.bin (.reg R.p) .sub (.reg R.start))) ::
  .scalar (.store (.lit 9999) (.lit 2)) ::
  .scalar (.store (.lit 9996) (.lit 12108)) ::
  .scalar (.store (.lit 9997) (.bin (.reg R.kind) .add (.lit 6))) ::
  .scalar (.store (.lit 9999) (.lit 2)) ::
  .label Label.next_name.bytes ::
  next_name

def found_index : Code :=
  .scalar (.store (.lit 12010) (.reg R.start)) ::
  .scalar (.store (.lit 12011) (.bin (.reg R.p) .sub (.reg R.start))) ::
  .jump Label.halt.bytes ::
  .label Label.print.bytes ::
  print

def found : Code :=
  .branch ⟨(.load (.lit 12006)), .eq, (.lit 0)⟩ Label.print.bytes ::
  .branch ⟨(.reg R.index), .ne, (.load (.lit 12009))⟩ Label.next_name.bytes ::
  found_index

def scan : Code :=
  .branch ⟨(.load (.reg R.p)), .eq, (.lit 0)⟩ Label.found.bytes ::
  .branch ⟨(.load (.reg R.p)), .eq, (.lit 10)⟩ Label.found.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan.bytes ::
  .label Label.found.bytes ::
  found

def report_name : Code :=
  .scalar (.assign R.index (.bin (.reg R.index) .add (.lit 1))) ::
  .scalar (.assign R.start (.reg R.p)) ::
  .label Label.scan.bytes ::
  scan

def report : Code :=
  .scalar (.assign R.p (.reg R.names)) ::
  .scalar (.assign R.index (.lit 0)) ::
  .label Label.report_name.bytes ::
  report_name

def check_error : Code :=
  .scalar (.store (.lit 12006) (.lit 4)) ::
  .scalar (.store (.lit 12009) (.lit 1)) ::
  .branch ⟨(.reg R.kind), .ne, (.lit 3)⟩ Label.report.bytes ::
  .scalar (.store (.lit 12009) (.load (.bin (.reg R.base) .sub (.lit 2)))) ::
  .label Label.report.bytes ::
  report

def parse_error : Code :=
  .scalar (.store (.lit 12006) (.lit 2)) ::
  .scalar (.store (.lit 12008) (.load (.bin (.reg R.base) .sub (.lit 2)))) ::
  .scalar (.store (.lit 12009) (.lit 1)) ::
  .branch ⟨(.reg R.kind), .ne, (.lit 3)⟩ Label.report.bytes ::
  .scalar (.store (.lit 12009) (.load (.bin (.reg R.base) .sub (.lit 3)))) ::
  .jump Label.report.bytes ::
  .label Label.check_error.bytes ::
  check_error

def term_suffix : Code :=
  .scalar (.store (.lit 12112) (.lit 116)) ::
  .scalar (.store (.lit 12113) (.lit 101)) ::
  .scalar (.store (.lit 12114) (.lit 114)) ::
  .scalar (.store (.lit 12115) (.lit 109)) ::
  .scalar (.store (.lit 12116) (.lit 10)) ::
  .jump Label.report.bytes ::
  .label Label.parse_error.bytes ::
  parse_error

def logic_suffix : Code :=
  .scalar (.store (.lit 12112) (.lit 108)) ::
  .scalar (.store (.lit 12113) (.lit 111)) ::
  .scalar (.store (.lit 12114) (.lit 103)) ::
  .scalar (.store (.lit 12115) (.lit 105)) ::
  .scalar (.store (.lit 12116) (.lit 99)) ::
  .scalar (.store (.lit 12117) (.lit 10)) ::
  .jump Label.report.bytes ::
  .label Label.term_suffix.bytes ::
  term_suffix

def affine_suffix : Code :=
  .scalar (.store (.lit 12112) (.lit 97)) ::
  .scalar (.store (.lit 12113) (.lit 102)) ::
  .scalar (.store (.lit 12114) (.lit 102)) ::
  .scalar (.store (.lit 12115) (.lit 105)) ::
  .scalar (.store (.lit 12116) (.lit 110)) ::
  .scalar (.store (.lit 12117) (.lit 101)) ::
  .scalar (.store (.lit 12118) (.lit 10)) ::
  .jump Label.report.bytes ::
  .label Label.logic_suffix.bytes ::
  logic_suffix

def accepted : Code :=
  .scalar (.assign R.checked (.bin (.reg R.checked) .add (.reg R.count))) ::
  .scalar (.store (.lit 12006) (.lit 0)) ::
  .branch ⟨(.load (.lit 79)), .eq, (.lit 1)⟩ Label.next_job.bytes ::
  .branch ⟨(.reg R.kind), .eq, (.lit 3)⟩ Label.term_suffix.bytes ::
  .branch ⟨(.reg R.kind), .eq, (.lit 4)⟩ Label.logic_suffix.bytes ::
  affine_suffix

def verdict : Code :=
  .branch ⟨(.load (.bin (.reg R.base) .sub (.lit 1))), .ne, (.lit 1)⟩ Label.check_error.bytes ::
  .branch ⟨(.reg R.kind), .ne, (.lit 3)⟩ Label.accepted.bytes ::
  .branch ⟨(.load (.bin (.reg R.base) .sub (.lit 2))), .ne, (.reg R.count)⟩ Label.halt.bytes ::
  .label Label.accepted.bytes ::
  accepted

def select_checker : Code :=
  .scalar (.store (.bin (.reg R.base) .sub (.lit 4)) (.load (.lit 12012))) ::
  .scalar (.store (.bin (.reg R.base) .sub (.lit 2)) (.lit 0)) ::
  .scalar (.store (.bin (.reg R.base) .sub (.lit 1)) (.lit 0)) ::
  .scalar (.store (.lit 9999) (.bin (.reg R.parser) .add (.lit 1))) ::
  verdict

def restore : Code :=
  .scalar (.store (.bin (.reg R.base) .add (.reg R.p)) (.load (.bin (.lit 4000000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.p), .lt, (.reg R.words)⟩ Label.restore.bytes ::
  select_checker

def reset : Code :=
  .scalar (.store (.lit 9999) (.lit 1)) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.restore.bytes ::
  restore

def save : Code :=
  .scalar (.store (.bin (.lit 4000000) .add (.reg R.p)) (.load (.bin (.reg R.src) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.p), .lt, (.reg R.words)⟩ Label.save.bytes ::
  reset

def stage : Code :=
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.save.bytes ::
  save

def assigned : Code :=
  .scalar (.store (.reg R.index) (.lit 2)) ::
  .label Label.stage.bytes ::
  stage

def written : Code :=
  .branch ⟨(.load (.reg R.p)), .eq, (.load (.bin (.reg R.src) .add (.lit 2)))⟩ Label.assigned.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .branch ⟨(.reg R.p), .lt, (.bin (.reg R.image) .add (.reg R.size))⟩ Label.written.bytes ::
  .jump Label.stage.bytes ::
  .label Label.assigned.bytes ::
  assigned

def record_affine : Code :=
  .scalar (.assign R.index (.bin (.lit 12020) .add (.load (.bin (.reg R.src) .add (.lit 2))))) ::
  .scalar (.store (.reg R.index) (.lit 1)) ::
  .scalar (.assign R.p (.bin (.reg R.image) .add (.lit 1))) ::
  .label Label.written.bytes ::
  written

def compare : Code :=
  .branch ⟨(.load (.bin (.bin (.reg R.src) .add (.lit 3)) .add (.reg R.p))), .ne, (.load (.bin (.reg R.image) .add (.reg R.p)))⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.p), .lt, (.reg R.size)⟩ Label.compare.bytes ::
  record_affine

def begin_compare : Code :=
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.compare.bytes ::
  compare

def affine_frame : Code :=
  .scalar (.assign R.src (.bin (.reg R.base) .add (.lit 1572864))) ::
  .branch ⟨(.reg R.words), .lt, (.lit 3)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.words), .gt, (.bin (.bin (.bin (.bin (.bin (.lit 3) .add (.reg R.size)) .add (.reg R.stop)) .sub (.reg R.text)) .add (.reg R.stop)) .sub (.reg R.text))⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.load (.reg R.src))) ::
  .branch ⟨(.reg R.n), .eq, (.lit 0)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.n), .gt, (.lit 131072)⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.reg R.n))) ::
  .branch ⟨(.bin (.reg R.n) .add (.reg R.n)), .ne, (.reg R.size)⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.load (.bin (.reg R.src) .add (.lit 1)))) ::
  .branch ⟨(.reg R.n), .eq, (.lit 0)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.n), .gt, (.bin (.reg R.stop) .sub (.reg R.text))⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.words), .ne, (.bin (.bin (.bin (.lit 3) .add (.reg R.size)) .add (.reg R.n)) .add (.reg R.n))⟩ Label.halt.bytes ::
  .branch ⟨(.load (.bin (.reg R.src) .add (.lit 2))), .gt, (.lit 26)⟩ Label.halt.bytes ::
  begin_compare

def end_actions : Code :=
  .branch ⟨(.reg R.n), .ne, (.reg R.count)⟩ Label.halt.bytes ::
  .scalar (.store (.lit 12016) (.load (.bin (.reg R.base) .sub (.lit 5)))) ::
  .jump Label.stage.bytes ::
  .label Label.affine_frame.bytes ::
  affine_frame

def operand : Code :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 2))) ::
  .branch ⟨(.reg R.p), .lt, (.bin (.reg R.src) .add (.reg R.words))⟩ Label.action.bytes ::
  end_actions

def action : Code :=
  .branch ⟨(.load (.reg R.p)), .gt, (.lit 8)⟩ Label.halt.bytes ::
  .branch ⟨(.load (.reg R.p)), .lt, (.lit 7)⟩ Label.operand.bytes ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .label Label.operand.bytes ::
  operand

def begin_actions : Code :=
  .scalar (.assign R.p (.bin (.reg R.src) .add (.lit 1))) ::
  .scalar (.assign R.n (.lit 0)) ::
  .label Label.action.bytes ::
  action

def term_frame : Code :=
  .branch ⟨(.load (.bin (.reg R.base) .sub (.lit 3))), .ne, (.reg R.count)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.words), .lt, (.lit 3)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.words), .gt, (.lit 1048577)⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.load (.reg R.src))) ::
  .branch ⟨(.reg R.n), .gt, (.lit 524288)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.n), .gt, (.reg R.budget)⟩ Label.halt.bytes ::
  .branch ⟨(.bin (.bin (.reg R.n) .add (.reg R.n)) .add (.lit 1)), .ne, (.reg R.words)⟩ Label.halt.bytes ::
  begin_actions

def logic_frame : Code :=
  .branch ⟨(.reg R.words), .lt, (.lit 8)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.words), .gt, (.lit 1024578)⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.load (.reg R.src))) ::
  .branch ⟨(.reg R.n), .eq, (.lit 0)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.n), .gt, (.lit 8192)⟩ Label.halt.bytes ::
  .scalar (.assign R.goal (.load (.bin (.reg R.src) .add (.lit 1)))) ::
  .branch ⟨(.reg R.goal), .lt, (.bin (.bin (.bin (.lit 524290) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n))⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.goal), .gt, (.bin (.bin (.lit 524288) .add (.reg R.words)) .sub (.lit 3))⟩ Label.halt.bytes ::
  .jump Label.stage.bytes ::
  .label Label.term_frame.bytes ::
  term_frame

def frame : Code :=
  .branch ⟨(.reg R.kind), .eq, (.lit 3)⟩ Label.term_frame.bytes ::
  .branch ⟨(.reg R.kind), .eq, (.lit 5)⟩ Label.affine_frame.bytes ::
  logic_frame

def validate : Code :=
  .scalar (.store (.lit 12006) (.lit 3)) ::
  .scalar (.assign R.src (.bin (.reg R.base) .add (.lit 524288))) ::
  .branch ⟨(.load (.bin (.reg R.base) .sub (.lit 2))), .ne, (.lit 0)⟩ Label.parse_error.bytes ::
  frame

def returned : Code :=
  .scalar (.assign R.words (.load (.bin (.reg R.base) .sub (.lit 1)))) ::
  .branch ⟨(.reg R.words), .eq, (.lit 0)⟩ Label.parse_error.bytes ::
  validate

def select_parser : Code :=
  .scalar (.store (.bin (.reg R.base) .sub (.lit 4)) (.load (.lit 12012))) ::
  .scalar (.store (.bin (.reg R.base) .sub (.lit 1)) (.lit 0)) ::
  .scalar (.store (.lit 9999) (.reg R.parser)) ::
  returned

def invoke : Code :=
  .scalar (.assign R.parser (.bin (.bin (.lit 4) .add (.reg R.kind)) .add (.reg R.kind))) ::
  select_parser

def term_payload : Code :=
  .branch ⟨(.reg R.p), .eq, (.load (.lit 12014))⟩ Label.invoke.bytes ::
  .scalar (.store (.bin (.bin (.reg R.dst) .add (.lit 1)) .add (.reg R.p)) (.load (.bin (.lit 3705120) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.term_payload.bytes ::
  .label Label.invoke.bytes ::
  invoke

def payload_header : Code :=
  .scalar (.assign R.dst (.bin (.bin (.reg R.dst) .add (.lit 1)) .add (.reg R.p))) ::
  .scalar (.store (.reg R.dst) (.load (.lit 12014))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.term_payload.bytes ::
  term_payload

def term_source : Code :=
  .branch ⟨(.reg R.p), .eq, (.load (.lit 12013))⟩ Label.payload_header.bytes ::
  .scalar (.store (.bin (.bin (.reg R.dst) .add (.lit 1)) .add (.reg R.p)) (.load (.bin (.lit 800000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.term_source.bytes ::
  .label Label.payload_header.bytes ::
  payload_header

def source_header : Code :=
  .scalar (.assign R.dst (.bin (.bin (.reg R.dst) .add (.lit 2)) .add (.reg R.size))) ::
  .scalar (.store (.reg R.dst) (.load (.lit 12013))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.term_source.bytes ::
  term_source

def term_image : Code :=
  .branch ⟨(.reg R.p), .eq, (.reg R.size)⟩ Label.source_header.bytes ::
  .scalar (.store (.bin (.bin (.reg R.dst) .add (.lit 2)) .add (.reg R.p)) (.load (.bin (.reg R.image) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.term_image.bytes ::
  .label Label.source_header.bytes ::
  source_header

def term_input : Code :=
  .branch ⟨(.reg R.job), .ne, (.reg R.end)⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.dst) .add (.lit 1)) (.reg R.size)) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.term_image.bytes ::
  term_image

def parse : Code :=
  .branch ⟨(.reg R.stop), .eq, (.reg R.text)⟩ Label.halt.bytes ::
  .scalar (.assign R.job (.bin (.reg R.stop) .add (.lit 1))) ::
  .branch ⟨(.reg R.kind), .ne, (.lit 3)⟩ Label.invoke.bytes ::
  term_input

def character : Code :=
  .branch ⟨(.reg R.stop), .ge, (.reg R.end)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.stop), .gt, (.bin (.reg R.text) .add (.reg R.n))⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.stop))) ::
  .branch ⟨(.reg R.ch), .gt, (.lit 127)⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.dst) (.reg R.ch)) ::
  .branch ⟨(.reg R.ch), .eq, (.lit 0)⟩ Label.parse.bytes ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.assign R.stop (.bin (.reg R.stop) .add (.lit 1))) ::
  .jump Label.character.bytes ::
  .label Label.parse.bytes ::
  parse

def copy_text : Code :=
  .scalar (.assign R.stop (.reg R.text)) ::
  .label Label.character.bytes ::
  character

def copy_image : Code :=
  .branch ⟨(.reg R.p), .eq, (.bin (.reg R.image) .add (.reg R.size))⟩ Label.copy_text.bytes ::
  .scalar (.store (.reg R.dst) (.load (.reg R.p))) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.copy_image.bytes ::
  .label Label.copy_text.bytes ::
  copy_text

def affine_input : Code :=
  .scalar (.store (.reg R.dst) (.reg R.size)) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.assign R.p (.reg R.image)) ::
  .label Label.copy_image.bytes ::
  copy_image

def choose_packet : Code :=
  .scalar (.assign R.dst (.reg R.base)) ::
  .scalar (.assign R.n (.reg R.budget)) ::
  .branch ⟨(.reg R.kind), .eq, (.lit 3)⟩ Label.copy_text.bytes ::
  .scalar (.assign R.n (.lit 131072)) ::
  .branch ⟨(.reg R.kind), .eq, (.lit 5)⟩ Label.affine_input.bytes ::
  .scalar (.assign R.n (.lit 262144)) ::
  .jump Label.copy_text.bytes ::
  .label Label.affine_input.bytes ::
  affine_input

def payload : Code :=
  .scalar (.assign R.text (.reg R.p)) ::
  .scalar (.store (.lit 9999) (.lit 1)) ::
  choose_packet

def name_end : Code :=
  .branch ⟨(.reg R.p), .eq, (.reg R.start)⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.ch), .eq, (.lit 0)⟩ Label.payload.bytes ::
  .branch ⟨(.reg R.kind), .ne, (.lit 3)⟩ Label.halt.bytes ::
  .jump Label.name.bytes ::
  .label Label.payload.bytes ::
  payload

def advance : Code :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.letter.bytes ::
  .label Label.name_end.bytes ::
  name_end

def validate_letter : Code :=
  .branch ⟨(.reg R.ch), .eq, (.lit 95)⟩ Label.advance.bytes ::
  .branch ⟨(.reg R.ch), .lt, (.lit 48)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.ch), .le, (.lit 57)⟩ Label.advance.bytes ::
  .branch ⟨(.reg R.ch), .lt, (.lit 65)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.ch), .le, (.lit 90)⟩ Label.advance.bytes ::
  .branch ⟨(.reg R.ch), .lt, (.lit 97)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.ch), .gt, (.lit 122)⟩ Label.halt.bytes ::
  .label Label.advance.bytes ::
  advance

def read_letter : Code :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨(.reg R.ch), .eq, (.lit 0)⟩ Label.name_end.bytes ::
  .branch ⟨(.reg R.ch), .eq, (.lit 10)⟩ Label.name_end.bytes ::
  validate_letter

def letter : Code :=
  .branch ⟨(.reg R.p), .ge, (.reg R.end)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.p), .gt, (.bin (.reg R.names) .add (.reg R.budget))⟩ Label.halt.bytes ::
  read_letter

def name : Code :=
  .scalar (.assign R.start (.reg R.p)) ::
  .scalar (.assign R.count (.bin (.reg R.count) .add (.lit 1))) ::
  .branch ⟨(.bin (.reg R.checked) .add (.reg R.count)), .gt, (.load (.lit 12004))⟩ Label.halt.bytes ::
  .label Label.letter.bytes ::
  letter

def read_kind : Code :=
  .scalar (.assign R.kind (.load (.reg R.job))) ::
  .scalar (.store (.lit 12007) (.reg R.kind)) ::
  .branch ⟨(.reg R.kind), .lt, (.lit 3)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.kind), .gt, (.lit 5)⟩ Label.halt.bytes ::
  .scalar (.assign R.names (.bin (.reg R.job) .add (.lit 1))) ::
  .scalar (.assign R.p (.reg R.names)) ::
  .scalar (.assign R.count (.lit 0)) ::
  .label Label.name.bytes ::
  name

def next_job : Code :=
  .scalar (.store (.lit 12006) (.lit 1)) ::
  .branch ⟨(.reg R.job), .eq, (.reg R.end)⟩ Label.finish.bytes ::
  read_kind

def fragments : Code :=
  .scalar (.store (.lit 12100) (.lit 99)) ::
  .scalar (.store (.lit 12101) (.lit 104)) ::
  .scalar (.store (.lit 12102) (.lit 101)) ::
  .scalar (.store (.lit 12103) (.lit 99)) ::
  .scalar (.store (.lit 12104) (.lit 107)) ::
  .scalar (.store (.lit 12105) (.lit 101)) ::
  .scalar (.store (.lit 12106) (.lit 100)) ::
  .scalar (.store (.lit 12107) (.lit 32)) ::
  .scalar (.store (.lit 12108) (.lit 32)) ::
  .scalar (.store (.lit 12109) (.lit 98)) ::
  .scalar (.store (.lit 12110) (.lit 121)) ::
  .scalar (.store (.lit 12111) (.lit 32)) ::
  .label Label.next_job.bytes ::
  next_job

def configure : Code :=
  .scalar (.assign R.base (.bin (.lit 16777216) .add (.lit 524288))) ::
  .scalar (.assign R.checked (.lit 0)) ::
  .scalar (.assign R.budget (.lit 131072)) ::
  .branch ⟨(.load (.lit 12012)), .ne, (.lit 524288)⟩ Label.fragments.bytes ::
  .scalar (.assign R.budget (.lit 786432)) ::
  .label Label.fragments.bytes ::
  fragments

def bounds : Code :=
  .branch ⟨(.reg R.job), .gt, (.reg R.end)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.end), .gt, (.lit 16777216)⟩ Label.halt.bytes ::
  .branch ⟨(.bin (.reg R.end) .sub (.reg R.job)), .gt, (.lit 1048576)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.image), .gt, (.lit 16777216)⟩ Label.halt.bytes ::
  .branch ⟨(.reg R.size), .gt, (.lit 524288)⟩ Label.halt.bytes ::
  .branch ⟨(.bin (.reg R.image) .add (.reg R.size)), .gt, (.lit 16777216)⟩ Label.halt.bytes ::
  .branch ⟨(.load (.lit 12013)), .gt, (.lit 131072)⟩ Label.halt.bytes ::
  .branch ⟨(.load (.lit 12014)), .gt, (.lit 241664)⟩ Label.halt.bytes ::
  configure

def arguments : Code :=
  .scalar (.assign R.job (.load (.lit 12000))) ::
  .scalar (.assign R.end (.load (.lit 12001))) ::
  .scalar (.assign R.image (.load (.lit 12002))) ::
  .scalar (.assign R.size (.load (.lit 12003))) ::
  bounds

def clear_results : Code :=
  .scalar (.store (.reg R.p) (.lit 0)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨(.reg R.p), .le, (.lit 12046)⟩ Label.clear_results.bytes ::
  arguments

def clear : Code :=
  .scalar (.store (.lit 12016) (.lit 0)) ::
  .scalar (.assign R.p (.lit 12020)) ::
  .label Label.clear_results.bytes ::
  clear_results

def entry : Code :=
  .scalar (.store (.lit 12005) (.lit 0)) ::
  .scalar (.store (.lit 12006) (.lit 1)) ::
  .scalar (.store (.lit 12007) (.lit 0)) ::
  .scalar (.store (.lit 12008) (.lit 0)) ::
  .scalar (.store (.lit 12009) (.lit 0)) ::
  .scalar (.store (.lit 12010) (.lit 0)) ::
  .scalar (.store (.lit 12011) (.lit 0)) ::
  clear

end B

def Label.cursor : Label → Code
  | .clear_results => B.clear_results
  | .fragments => B.fragments
  | .next_job => B.next_job
  | .name => B.name
  | .letter => B.letter
  | .advance => B.advance
  | .name_end => B.name_end
  | .payload => B.payload
  | .affine_input => B.affine_input
  | .copy_image => B.copy_image
  | .copy_text => B.copy_text
  | .character => B.character
  | .parse => B.parse
  | .term_image => B.term_image
  | .source_header => B.source_header
  | .term_source => B.term_source
  | .payload_header => B.payload_header
  | .term_payload => B.term_payload
  | .invoke => B.invoke
  | .term_frame => B.term_frame
  | .action => B.action
  | .operand => B.operand
  | .affine_frame => B.affine_frame
  | .compare => B.compare
  | .written => B.written
  | .assigned => B.assigned
  | .stage => B.stage
  | .save => B.save
  | .restore => B.restore
  | .accepted => B.accepted
  | .logic_suffix => B.logic_suffix
  | .term_suffix => B.term_suffix
  | .parse_error => B.parse_error
  | .check_error => B.check_error
  | .report => B.report
  | .report_name => B.report_name
  | .scan => B.scan
  | .found => B.found
  | .print => B.print
  | .next_name => B.next_name
  | .finish => B.finish
  | .halt => B.halt

def Label.index : Label → Nat
  | .clear_results => 9
  | .fragments => 30
  | .next_job => 43
  | .name => 53
  | .letter => 57
  | .advance => 70
  | .name_end => 73
  | .payload => 79
  | .affine_input => 89
  | .copy_image => 93
  | .copy_text => 99
  | .character => 101
  | .parse => 111
  | .term_image => 118
  | .source_header => 123
  | .term_source => 127
  | .payload_header => 132
  | .term_payload => 136
  | .invoke => 141
  | .term_frame => 162
  | .action => 172
  | .operand => 176
  | .affine_frame => 182
  | .compare => 197
  | .written => 204
  | .assigned => 209
  | .stage => 211
  | .save => 213
  | .restore => 219
  | .accepted => 230
  | .logic_suffix => 244
  | .term_suffix => 252
  | .parse_error => 259
  | .check_error => 266
  | .report => 271
  | .report_name => 274
  | .scan => 277
  | .found => 282
  | .print => 288
  | .next_name => 298
  | .finish => 303
  | .halt => 308

set_option maxRecDepth 4096 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.HostedProof
