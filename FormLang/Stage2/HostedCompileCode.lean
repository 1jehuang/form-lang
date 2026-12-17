import FormLang.Stage2.NamedControlRun

/-! Resolved listing of `bootstrap/compile.form` (Linux seed slot 23).
A source label names the suffix *after* the label. `before_N` and `after_N` bracket the
port call on source line N without inserting any commands. `HostedCompileSource`
checks this entire listing against the source bytes in the seed manifest. -/
namespace FormLang.Stage2.HostedCompile
open NamedControl

abbrev St := NamedScalar.State 23
abbrev Code := List (Cmd 23)

namespace R
abbrev path : Fin 23 := 0
abbrev name : Fin 23 := 1
abbrev p : Fin 23 := 2
abbrev q : Fin 23 := 3
abbrev ch : Fin 23 := 4
abbrev stem : Fin 23 := 5
abbrev ext : Fin 23 := 6
abbrev free : Fin 23 := 7
abbrev left : Fin 23 := 8
abbrev n : Fin 23 := 9
abbrev w : Fin 23 := 10
abbrev base : Fin 23 := 11
abbrev serial : Fin 23 := 12
abbrev start : Fin 23 := 13
abbrev last : Fin 23 := 14
abbrev limit : Fin 23 := 15
abbrev code : Fin 23 := 16
abbrev kind : Fin 23 := 17
abbrev image : Fin 23 := 18
abbrev dst : Fin 23 := 19
abbrev i : Fin 23 := 20
abbrev budget : Fin 23 := 21
abbrev bound : Fin 23 := 22
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "path", octets% "name", octets% "p", octets% "q",
   octets% "ch", octets% "stem", octets% "ext", octets% "free",
   octets% "left", octets% "n", octets% "w", octets% "base",
   octets% "serial", octets% "start", octets% "last", octets% "limit",
   octets% "code", octets% "kind", octets% "image", octets% "dst",
   octets% "i", octets% "budget", octets% "bound"]

inductive Label where
  | setup | root_path | scan | suffix | suffix_test
  | read_source | local_source | read_root | check_root | stem_copy
  | body_copy | resolve | indexed | snapshot | requests
  | request | directory | copy_name | letter | valid
  | extension | append_ext | read_next | bounded | check_import
  | resolved | save | normalized | restore | jobs
  | find_end | split | save_job | assembled | sealed
  | program | assemble_input | save_plan | sys_text | assemble_output
  | raw | compiler_input | internal | compiled | stage_rows
  | stage_payload | stage_table | install_payload | install_serial | final_image
  | isa_copy | choose | elf | copy_elf | other
  | serialized | copy | isa | length | size
  | verify | term | logic | failed | export_request
  | record | find_body | found_body | ascii | insert
  | compare | shift | keep | emit_record | emit_name
  | emit_suffix | emit_ext | emit_body | success | halt

def Label.bytes : Label → NamedParse.Bytes
  | .setup => octets% "setup"
  | .root_path => octets% "root_path"
  | .scan => octets% "scan"
  | .suffix => octets% "suffix"
  | .suffix_test => octets% "suffix_test"
  | .read_source => octets% "read_source"
  | .local_source => octets% "local_source"
  | .read_root => octets% "read_root"
  | .check_root => octets% "check_root"
  | .stem_copy => octets% "stem_copy"
  | .body_copy => octets% "body_copy"
  | .resolve => octets% "resolve"
  | .indexed => octets% "indexed"
  | .snapshot => octets% "snapshot"
  | .requests => octets% "requests"
  | .request => octets% "request"
  | .directory => octets% "directory"
  | .copy_name => octets% "copy_name"
  | .letter => octets% "letter"
  | .valid => octets% "valid"
  | .extension => octets% "extension"
  | .append_ext => octets% "append_ext"
  | .read_next => octets% "read_next"
  | .bounded => octets% "bounded"
  | .check_import => octets% "check_import"
  | .resolved => octets% "resolved"
  | .save => octets% "save"
  | .normalized => octets% "normalized"
  | .restore => octets% "restore"
  | .jobs => octets% "jobs"
  | .find_end => octets% "find_end"
  | .split => octets% "split"
  | .save_job => octets% "save_job"
  | .assembled => octets% "assembled"
  | .sealed => octets% "sealed"
  | .program => octets% "program"
  | .assemble_input => octets% "assemble_input"
  | .save_plan => octets% "save_plan"
  | .sys_text => octets% "sys_text"
  | .assemble_output => octets% "assemble_output"
  | .raw => octets% "raw"
  | .compiler_input => octets% "compiler_input"
  | .internal => octets% "internal"
  | .compiled => octets% "compiled"
  | .stage_rows => octets% "stage_rows"
  | .stage_payload => octets% "stage_payload"
  | .stage_table => octets% "stage_table"
  | .install_payload => octets% "install_payload"
  | .install_serial => octets% "install_serial"
  | .final_image => octets% "final_image"
  | .isa_copy => octets% "isa_copy"
  | .choose => octets% "choose"
  | .elf => octets% "elf"
  | .copy_elf => octets% "copy_elf"
  | .other => octets% "other"
  | .serialized => octets% "serialized"
  | .copy => octets% "copy"
  | .isa => octets% "isa"
  | .length => octets% "length"
  | .size => octets% "size"
  | .verify => octets% "verify"
  | .term => octets% "term"
  | .logic => octets% "logic"
  | .failed => octets% "failed"
  | .export_request => octets% "export_request"
  | .record => octets% "record"
  | .find_body => octets% "find_body"
  | .found_body => octets% "found_body"
  | .ascii => octets% "ascii"
  | .insert => octets% "insert"
  | .compare => octets% "compare"
  | .shift => octets% "shift"
  | .keep => octets% "keep"
  | .emit_record => octets% "emit_record"
  | .emit_name => octets% "emit_name"
  | .emit_suffix => octets% "emit_suffix"
  | .emit_ext => octets% "emit_ext"
  | .emit_body => octets% "emit_body"
  | .success => octets% "success"
  | .halt => octets% "halt"

namespace B

def halt : Code := []

def success : Code :=
  .scalar (.store (.lit 75) (.lit 0)) ::
  .label Label.halt.bytes ::
  halt

def after_603 : Code :=
  .scalar (.store (.lit 72) (.lit 7000000)) ::
  .scalar (.store (.lit 73) (.bin (.reg R.dst) .sub (.lit 7000000))) ::
  .scalar (.store (.lit 74) (.lit 1)) ::
  .label Label.success.bytes ::
  success

def before_603 : Code :=
  .scalar (.store (.lit 9999) (.lit 6)) ::
  after_603

def emit_body : Code :=
  .branch ⟨.reg R.dst, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.dst) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .ne, .lit 0⟩ Label.emit_body.bytes ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 2))) ::
  .branch ⟨.reg R.i, .lt, .reg R.last⟩ Label.emit_record.bytes ::
  .scalar (.store (.reg R.dst) (.lit 0)) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .scalar (.store (.lit 2999998) (.bin (.reg R.kind) .sub (.lit 5))) ::
  .scalar (.store (.lit 2999999) (.bin (.reg R.dst) .sub (.lit 7000016))) ::
  .scalar (.store (.lit 9995) (.lit 7000000)) ::
  .scalar (.store (.lit 9996) (.lit 2999998)) ::
  .scalar (.store (.lit 9997) (.lit 16)) ::
  .scalar (.store (.lit 9998) (.lit 1)) ::
  before_603

def emit_ext : Code :=
  .branch ⟨.reg R.dst, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.dst) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .ne, .lit 0⟩ Label.emit_ext.bytes ::
  .scalar (.assign R.p (.load (.bin (.reg R.i) .add (.lit 1)))) ::
  .label Label.emit_body.bytes ::
  emit_body

def emit_suffix : Code :=
  .scalar (.assign R.p (.load (.lit 1013))) ::
  .label Label.emit_ext.bytes ::
  emit_ext

def emit_name : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.emit_suffix.bytes ::
  .branch ⟨.reg R.dst, .ge, .reg R.limit⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.dst) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.lit 1))) ::
  .jump Label.emit_name.bytes ::
  .label Label.emit_suffix.bytes ::
  emit_suffix

def emit_record : Code :=
  .scalar (.assign R.p (.load (.reg R.i))) ::
  .label Label.emit_name.bytes ::
  emit_name

def keep : Code :=
  .scalar (.store (.reg R.i) (.reg R.stem)) ::
  .scalar (.store (.bin (.reg R.i) .add (.lit 1)) (.reg R.start)) ::
  .scalar (.assign R.last (.bin (.reg R.last) .add (.lit 2))) ::
  .branch ⟨.reg R.p, .lt, .reg R.free⟩ Label.record.bytes ::
  .branch ⟨.reg R.p, .ne, .reg R.free⟩ Label.halt.bytes ::
  .scalar (.assign R.i (.lit 3000000)) ::
  .scalar (.assign R.dst (.lit 7000016)) ::
  .scalar (.assign R.limit (.lit 9097167)) ::
  .label Label.emit_record.bytes ::
  emit_record

def shift : Code :=
  .scalar (.store (.reg R.i) (.reg R.q)) ::
  .scalar (.store (.bin (.reg R.i) .add (.lit 1)) (.load (.bin (.reg R.i) .sub (.lit 1)))) ::
  .scalar (.assign R.i (.bin (.reg R.i) .sub (.lit 2))) ::
  .jump Label.insert.bytes ::
  .label Label.keep.bytes ::
  keep

def compare : Code :=
  .branch ⟨.load (.bin (.reg R.q) .add (.reg R.n)), .lt,
    .load (.bin (.reg R.stem) .add (.reg R.n))⟩ Label.keep.bytes ::
  .branch ⟨.load (.bin (.reg R.q) .add (.reg R.n)), .gt,
    .load (.bin (.reg R.stem) .add (.reg R.n))⟩ Label.shift.bytes ::
  .branch ⟨.load (.bin (.reg R.stem) .add (.reg R.n)), .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.lit 1))) ::
  .jump Label.compare.bytes ::
  .label Label.shift.bytes ::
  shift

def insert : Code :=
  .branch ⟨.reg R.i, .eq, .lit 3000000⟩ Label.keep.bytes ::
  .scalar (.assign R.q (.load (.bin (.reg R.i) .sub (.lit 2)))) ::
  .scalar (.assign R.n (.lit 0)) ::
  .label Label.compare.bytes ::
  compare

def ascii : Code :=
  .branch ⟨.load (.reg R.p), .gt, .lit 127⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .ne, .lit 0⟩ Label.ascii.bytes ::
  .scalar (.assign R.i (.reg R.last)) ::
  .label Label.insert.bytes ::
  insert

def found_body : Code :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.start (.reg R.p)) ::
  .label Label.ascii.bytes ::
  ascii

def find_body : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.found_body.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.find_body.bytes ::
  .label Label.found_body.bytes ::
  found_body

def record : Code :=
  .branch ⟨.reg R.last, .ge, .lit 3008192⟩ Label.halt.bytes ::
  .scalar (.assign R.stem (.reg R.p)) ::
  .branch ⟨.reg R.p, .ne, .lit 400000⟩ Label.find_body.bytes ::
  .scalar (.assign R.stem (.load (.lit 1649))) ::
  .label Label.find_body.bytes ::
  find_body

def export_request : Code :=
  .scalar (.store (.lit 75) (.lit 647)) ::
  .scalar (.assign R.p (.lit 400000)) ::
  .scalar (.assign R.last (.lit 3000000)) ::
  .label Label.record.bytes ::
  record

def failed : Code :=
  .scalar (.store (.lit 75) (.lit 61)) ::
  .branch ⟨.load (.lit 12007), .ne, .lit 3⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.lit 60)) ::
  .jump Label.halt.bytes ::
  .label Label.export_request.bytes ::
  export_request

def logic : Code :=
  .branch ⟨.reg R.code, .gt, .lit 9⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 43) .add (.reg R.code))) ::
  .jump Label.halt.bytes ::
  .label Label.failed.bytes ::
  failed

def term : Code :=
  .branch ⟨.reg R.code, .gt, .lit 4⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 39) .add (.reg R.code))) ::
  .jump Label.halt.bytes ::
  .label Label.logic.bytes ::
  logic

def after_487 : Code :=
  .branch ⟨.load (.lit 12005), .eq, .lit 1⟩ Label.success.bytes ::
  .scalar (.store (.lit 75) (.lit 39)) ::
  .branch ⟨.load (.lit 12006), .eq, .lit 1⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.lit 58)) ::
  .branch ⟨.load (.lit 12006), .eq, .lit 3⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 12006), .eq, .lit 4⟩ Label.failed.bytes ::
  .branch ⟨.load (.lit 12006), .ne, .lit 2⟩ Label.halt.bytes ::
  .scalar (.assign R.code (.load (.lit 12008))) ::
  .branch ⟨.load (.lit 12007), .eq, .lit 3⟩ Label.term.bytes ::
  .branch ⟨.load (.lit 12007), .eq, .lit 4⟩ Label.logic.bytes ::
  .branch ⟨.reg R.code, .gt, .lit 5⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 52) .add (.reg R.code))) ::
  .jump Label.halt.bytes ::
  .label Label.term.bytes ::
  term

def before_487 : Code :=
  .scalar (.store (.lit 9999) (.lit 21)) ::
  after_487

def verify : Code :=
  .scalar (.store (.lit 12002) (.lit 2100000)) ::
  .scalar (.store (.lit 12003) (.load (.lit 76))) ::
  before_487

def size : Code :=
  .scalar (.store (.lit 73) (.reg R.n)) ::
  .branch ⟨.reg R.ext, .eq, .lit 0⟩ Label.success.bytes ::
  .label Label.verify.bytes ::
  verify

def length : Code :=
  .scalar (.assign R.n (.bin (.reg R.w) .add (.reg R.w))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.reg R.n))) ::
  .branch ⟨.load (.lit 74), .eq, .lit 4⟩ Label.size.bytes ::
  .scalar (.assign R.n (.bin (.reg R.n) .add (.reg R.n))) ::
  .label Label.size.bytes ::
  size

def isa : Code :=
  .scalar (.store (.lit 72) (.lit 2100000)) ::
  .scalar (.assign R.w (.load (.lit 76))) ::
  .label Label.length.bytes ::
  length

def copy : Code :=
  .scalar (.store (.bin (.lit 2800000) .add (.reg R.p)) (.load (.bin (.reg R.start) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.copy.bytes ::
  .jump Label.length.bytes ::
  .label Label.isa.bytes ::
  isa

def serialized : Code :=
  .scalar (.store (.lit 75) (.lit 38)) ::
  .scalar (.assign R.start (.reg R.serial)) ::
  .scalar (.assign R.w (.load (.bin (.reg R.start) .sub (.lit 1)))) ::
  .branch ⟨.reg R.w, .le, .lit 1048576⟩ Label.halt.bytes ::
  .scalar (.assign R.w (.bin (.reg R.w) .sub (.lit 1048576))) ::
  .branch ⟨.reg R.w, .gt,
    .bin (.bin (.bin (.bin (.reg R.n) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n)⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.copy.bytes ::
  copy

def other : Code :=
  .branch ⟨.reg R.kind, .eq, .lit 2⟩ Label.isa.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 3⟩ Label.halt.bytes ::
  .label Label.serialized.bytes ::
  serialized

def copy_elf : Code :=
  .branch ⟨.load (.bin (.reg R.start) .add (.reg R.p)), .gt, .lit 4294967295⟩ Label.other.bytes ::
  .scalar (.store (.bin (.lit 3700000) .add (.reg R.p)) (.load (.bin (.reg R.start) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.copy_elf.bytes ::
  .scalar (.store (.lit 12014) (.bin (.reg R.w) .sub (.lit 5120))) ::
  .branch ⟨.reg R.kind, .eq, .lit 2⟩ Label.isa.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 3⟩ Label.serialized.bytes ::
  .scalar (.store (.lit 72) (.lit 3700000)) ::
  .scalar (.store (.lit 74) (.lit 4)) ::
  .jump Label.length.bytes ::
  .label Label.other.bytes ::
  other

def elf : Code :=
  .scalar (.store (.lit 75) (.lit 37)) ::
  .scalar (.assign R.start (.bin (.lit 16777216) .add (.lit 5242880))) ::
  .scalar (.assign R.w (.load (.bin (.reg R.start) .sub (.lit 1)))) ::
  .branch ⟨.reg R.w, .le, .lit 5248000⟩ Label.other.bytes ::
  .branch ⟨.reg R.w, .gt, .lit 5489664⟩ Label.other.bytes ::
  .scalar (.assign R.w (.bin (.reg R.w) .sub (.lit 5242880))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.copy_elf.bytes ::
  copy_elf

def choose : Code :=
  .branch ⟨.reg R.kind, .eq, .lit 1⟩ Label.elf.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 4⟩ Label.elf.bytes ::
  .branch ⟨.load (.lit 12004), .eq, .lit 0⟩ Label.other.bytes ::
  .label Label.elf.bytes ::
  elf

def isa_copy : Code :=
  .branch ⟨.reg R.p, .eq, .reg R.w⟩ Label.choose.bytes ::
  .branch ⟨.reg R.p, .gt, .reg R.w⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.lit 2100000) .add (.reg R.p)) (.load (.bin (.reg R.image) .add (.reg R.p)))) ::
  .scalar (.store (.bin (.lit 2100001) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 1)))) ::
  .scalar (.store (.bin (.lit 2100002) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 2)))) ::
  .scalar (.store (.bin (.lit 2100003) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 3)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .jump Label.isa_copy.bytes ::
  .label Label.choose.bytes ::
  choose

def final_image : Code :=
  .scalar (.store (.lit 76) (.reg R.w)) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.isa_copy.bytes ::
  isa_copy

def install_serial : Code :=
  .branch ⟨.bin (.reg R.p) .add (.lit 4), .gt, .reg R.w⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.reg R.serial) .add (.lit 1))
    (.bin (.load (.bin (.reg R.serial) .add (.lit 1))) .add (.lit 1))) ::
  .scalar (.store (.bin (.bin (.reg R.serial) .add (.lit 2)) .add (.reg R.p))
    (.load (.bin (.reg R.image) .add (.reg R.p)))) ::
  .scalar (.store (.bin (.bin (.reg R.serial) .add (.lit 3)) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 1)))) ::
  .scalar (.store (.bin (.bin (.reg R.serial) .add (.lit 4)) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 2)))) ::
  .scalar (.store (.bin (.bin (.reg R.serial) .add (.lit 5)) .add (.reg R.p))
    (.load (.bin (.bin (.reg R.image) .add (.reg R.p)) .add (.lit 3)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.install_serial.bytes ::
  .label Label.final_image.bytes ::
  final_image

def install_payload : Code :=
  .scalar (.store (.bin (.reg R.start) .add (.reg R.p))
    (.load (.bin (.bin (.lit 9000000) .add (.reg R.w)) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.limit⟩ Label.install_payload.bytes ::
  .scalar (.assign R.image (.lit 9000000)) ::
  .branch ⟨.reg R.kind, .ne, .lit 3⟩ Label.final_image.bytes ::
  .scalar (.store (.bin (.reg R.serial) .sub (.lit 1)) (.bin (.lit 1048578) .add (.reg R.w))) ::
  .scalar (.store (.reg R.serial) (.lit 4)) ::
  .scalar (.store (.bin (.reg R.serial) .add (.lit 1)) (.lit 0)) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.install_serial.bytes ::
  install_serial

def after_393 : Code :=
  .branch ⟨.load (.lit 524285), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 524285), .gt, .reg R.w⟩ Label.halt.bytes ::
  .scalar (.assign R.w (.load (.lit 524285))) ::
  .branch ⟨.load (.lit 524287), .ne, .bin (.reg R.w) .add (.reg R.limit)⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.install_payload.bytes ::
  install_payload

def before_393 : Code :=
  .scalar (.store (.lit 9999) (.lit 37)) ::
  after_393

def stage_table : Code :=
  .scalar (.store (.bin (.reg R.dst) .add (.reg R.q))
    (.load (.bin (.bin (.lit 16777216) .add (.lit 4194304)) .add (.reg R.q)))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 4))) ::
  .branch ⟨.reg R.p, .le, .reg R.w⟩ Label.stage_table.bytes ::
  before_393

def stage_payload : Code :=
  .scalar (.store (.bin (.reg R.dst) .add (.reg R.p)) (.load (.bin (.reg R.start) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.limit⟩ Label.stage_payload.bytes ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.reg R.limit))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .scalar (.assign R.q (.lit 0)) ::
  .label Label.stage_table.bytes ::
  stage_table

def stage_rows : Code :=
  .scalar (.store (.bin (.reg R.dst) .add (.reg R.p)) (.load (.bin (.reg R.image) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.stage_rows.bytes ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 5120))) ::
  .scalar (.assign R.dst (.bin (.reg R.dst) .add (.reg R.w))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.stage_payload.bytes ::
  stage_payload

def compiled : Code :=
  .scalar (.store (.lit 75) (.lit 36)) ::
  .scalar (.assign R.w (.load (.bin (.reg R.image) .sub (.lit 1)))) ::
  .branch ⟨.reg R.w, .lt, .lit 2097152⟩ Label.halt.bytes ::
  .scalar (.assign R.w (.bin (.reg R.w) .sub (.lit 2097152))) ::
  .branch ⟨.reg R.w, .gt,
    .bin (.bin (.bin (.reg R.n) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n)⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8500000), .eq, .lit 0⟩ Label.final_image.bytes ::
  .scalar (.store (.lit 75) (.lit 99)) ::
  .branch ⟨.reg R.w, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.w, .gt, .lit 65536⟩ Label.halt.bytes ::
  .scalar (.store (.lit 8500001) (.reg R.w)) ::
  .scalar (.assign R.start (.bin (.lit 16777216) .add (.lit 5242880))) ::
  .scalar (.assign R.limit (.load (.bin (.reg R.start) .sub (.lit 1)))) ::
  .branch ⟨.reg R.limit, .le, .lit 5248000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.limit, .gt, .lit 5489664⟩ Label.halt.bytes ::
  .scalar (.assign R.limit (.bin (.reg R.limit) .sub (.lit 5248000))) ::
  .scalar (.store (.lit 8500002) (.reg R.limit)) ::
  .scalar (.assign R.dst (.bin (.lit 8500003) .add (.load (.lit 8500000)))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.stage_rows.bytes ::
  stage_rows

def after_352 : Code :=
  .label Label.compiled.bytes ::
  compiled

def internal : Code :=
  .scalar (.store (.lit 9999) (.lit 7)) ::
  after_352

def after_347 : Code :=
  .branch ⟨.load (.lit 8101), .ne, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 8102), .eq, .lit 0⟩ Label.halt.bytes ::
  .jump Label.compiled.bytes ::
  .label Label.internal.bytes ::
  internal

def before_347 : Code :=
  .scalar (.store (.lit 9999) (.lit 26)) ::
  after_347

def compiler_input : Code :=
  .scalar (.store (.bin (.reg R.base) .add (.reg R.p)) (.load (.bin (.lit 3500000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.n⟩ Label.compiler_input.bytes ::
  .branch ⟨.load (.lit 131), .eq, .lit 0⟩ Label.internal.bytes ::
  .scalar (.store (.lit 75) (.lit 622)) ::
  before_347

def after_339 : Code :=
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.compiler_input.bytes ::
  compiler_input

def before_339 : Code :=
  .scalar (.store (.lit 9999) (.lit 1)) ::
  after_339

def raw : Code :=
  .scalar (.store (.lit 77) (.reg R.n)) ::
  before_339

def assemble_output : Code :=
  .branch ⟨.load (.bin (.reg R.q) .add (.reg R.p)), .gt, .lit 255⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.q) .add (.reg R.p)), .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.lit 3500000) .add (.reg R.p)) (.load (.bin (.reg R.q) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.n⟩ Label.assemble_output.bytes ::
  .label Label.raw.bytes ::
  raw

def sys_text : Code :=
  .scalar (.assign R.q (.bin (.reg R.serial) .add (.reg R.left))) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.assemble_output.bytes ::
  assemble_output

def save_plan : Code :=
  .branch ⟨.reg R.p, .eq, .reg R.left⟩ Label.sys_text.bytes ::
  .scalar (.store (.bin (.lit 8500003) .add (.reg R.p)) (.load (.bin (.reg R.serial) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.save_plan.bytes ::
  .label Label.sys_text.bytes ::
  sys_text

def after_309 : Code :=
  .scalar (.store (.lit 75) (.lit 35)) ::
  .scalar (.assign R.n (.load (.bin (.reg R.base) .sub (.lit 1)))) ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.lit 99)) ::
  .scalar (.assign R.left (.load (.bin (.reg R.base) .sub (.lit 3)))) ::
  .branch ⟨.reg R.left, .gt, .lit 65536⟩ Label.halt.bytes ::
  .branch ⟨.reg R.n, .le, .reg R.left⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.bin (.reg R.n) .sub (.reg R.left))) ::
  .branch ⟨.reg R.n, .gt, .lit 131072⟩ Label.halt.bytes ::
  .scalar (.store (.lit 8500000) (.reg R.left)) ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.save_plan.bytes ::
  save_plan

def before_309 : Code :=
  .scalar (.store (.lit 9999) (.lit 8)) ::
  after_309

def assemble_input : Code :=
  .scalar (.store (.bin (.reg R.base) .add (.reg R.p)) (.load (.bin (.lit 3500000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.n⟩ Label.assemble_input.bytes ::
  before_309

def after_303 : Code :=
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.assemble_input.bytes ::
  assemble_input

def before_303 : Code :=
  .scalar (.store (.lit 9999) (.lit 1)) ::
  after_303

def language : Code :=
  .branch ⟨.load (.reg R.serial), .eq, .lit 1⟩ Label.raw.bytes ::
  before_303

def program : Code :=
  .scalar (.store (.lit 75) (.lit 34)) ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.halt.bytes ::
  language

def sealed : Code :=
  .scalar (.store (.lit 75) (.lit 29)) ::
  .branch ⟨.reg R.n, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 12004), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 12001), .le, .load (.lit 12000)⟩ Label.halt.bytes ::
  .branch ⟨.load (.lit 1000000), .ne, .lit 3⟩ Label.halt.bytes ::
  .jump Label.verify.bytes ::
  .label Label.program.bytes ::
  program

def assembled : Code :=
  .scalar (.store (.lit 12001) (.reg R.q)) ::
  .branch ⟨.reg R.kind, .eq, .lit 5⟩ Label.sealed.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 4⟩ Label.program.bytes ::
  .scalar (.store (.lit 75) (.lit 33)) ::
  .branch ⟨.load (.lit 12004), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.verify.bytes ::
  .jump Label.program.bytes ::
  .label Label.sealed.bytes ::
  sealed

def save_job : Code :=
  .branch ⟨.reg R.p, .eq, .reg R.w⟩ Label.assembled.bytes ::
  .branch ⟨.load (.bin (.reg R.serial) .add (.reg R.p)), .gt, .lit 127⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.q) (.load (.bin (.reg R.serial) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .jump Label.save_job.bytes ::
  .label Label.assembled.bytes ::
  assembled

def split : Code :=
  .scalar (.assign R.n (.bin (.reg R.p) .sub (.lit 1))) ::
  .scalar (.store (.lit 12013) (.reg R.n)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.store (.lit 12000) (.lit 1000000)) ::
  .scalar (.assign R.q (.lit 1000000)) ::
  .label Label.save_job.bytes ::
  save_job

def find_end : Code :=
  .branch ⟨.reg R.p, .ge, .reg R.w⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .gt, .lit 131073⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.reg R.serial) .add (.reg R.p)), .eq, .lit 0⟩ Label.split.bytes ::
  .branch ⟨.load (.bin (.reg R.serial) .add (.reg R.p)), .gt, .lit 255⟩ Label.halt.bytes ::
  .scalar (.store (.bin (.bin (.lit 800000) .add (.reg R.p)) .sub (.lit 1))
    (.load (.bin (.reg R.serial) .add (.reg R.p)))) ::
  .scalar (.store (.bin (.bin (.lit 3500000) .add (.reg R.p)) .sub (.lit 1))
    (.load (.bin (.reg R.serial) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.find_end.bytes ::
  .label Label.split.bytes ::
  split

def jobs : Code :=
  .scalar (.assign R.w (.load (.bin (.reg R.base) .sub (.lit 1)))) ::
  .branch ⟨.reg R.w, .lt, .lit 2⟩ Label.halt.bytes ::
  .branch ⟨.reg R.w, .gt, .lit 1048576⟩ Label.halt.bytes ::
  .scalar (.store (.lit 12004) (.load (.bin (.reg R.base) .sub (.lit 3)))) ::
  .branch ⟨.load (.lit 12004), .gt, .lit 131072⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.serial), .lt, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.serial), .gt, .lit 2⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 1)) ::
  .label Label.find_end.bytes ::
  find_end

def after_242 : Code :=
  .scalar (.store (.lit 75) (.lit 32)) ::
  .scalar (.assign R.code (.load (.bin (.reg R.base) .sub (.lit 2)))) ::
  .branch ⟨.reg R.code, .eq, .lit 0⟩ Label.jobs.bytes ::
  .branch ⟨.reg R.code, .gt, .lit 4⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 27) .add (.reg R.code))) ::
  .jump Label.halt.bytes ::
  .label Label.jobs.bytes ::
  jobs

def before_242 : Code :=
  .scalar (.store (.lit 9999) (.lit 16)) ::
  after_242

def restore : Code :=
  .scalar (.store (.bin (.reg R.dst) .add (.reg R.p)) (.load (.bin (.lit 800000) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.restore.bytes ::
  before_242

def normalized : Code :=
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.restore.bytes ::
  restore

def after_231 : Code :=
  .scalar (.store (.bin (.reg R.base) .sub (.lit 4)) (.load (.lit 12012))) ::
  .scalar (.assign R.dst (.reg R.base)) ::
  .branch ⟨.reg R.kind, .eq, .lit 5⟩ Label.normalized.bytes ::
  .scalar (.assign R.dst (.bin (.lit 16777216) .add (.lit 8500000))) ::
  .label Label.normalized.bytes ::
  normalized

def before_231 : Code :=
  .scalar (.store (.lit 9999) (.lit 1)) ::
  after_231

def save : Code :=
  .scalar (.store (.bin (.lit 800000) .add (.reg R.p)) (.load (.bin (.reg R.serial) .add (.reg R.p)))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.w⟩ Label.save.bytes ::
  before_231

def resolved : Code :=
  .branch ⟨.reg R.w, .lt, .lit 2⟩ Label.halt.bytes ::
  .branch ⟨.reg R.w, .gt, .bin (.reg R.budget) .add (.lit 2)⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.bin (.reg R.serial) .add (.reg R.w)) .sub (.lit 1)), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.kind, .ge, .lit 6⟩ Label.export_request.bytes ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.save.bytes ::
  save

def import_done : Code :=
  .scalar (.store (.reg R.free) (.lit 0)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .branch ⟨.reg R.start, .lt, .reg R.last⟩ Label.request.bytes ::
  .jump Label.resolve.bytes ::
  .label Label.resolved.bytes ::
  resolved

def check_import : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.free⟩ Label.check_import.bytes ::
  import_done

def after_202 : Code :=
  .scalar (.store (.lit 75) (.lit 27)) ::
  .branch ⟨.load (.lit 50005), .ne, .lit 1⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.lit 22)) ::
  .scalar (.assign R.n (.load (.lit 50006))) ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.left (.bin (.reg R.left) .sub (.reg R.n))) ::
  .scalar (.assign R.p (.reg R.free)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.reg R.n))) ::
  .label Label.check_import.bytes ::
  check_import

def before_202 : Code :=
  .scalar (.store (.lit 9999) (.lit 20)) ::
  after_202

def bounded : Code :=
  .scalar (.store (.lit 50000) (.lit 2)) ::
  .scalar (.store (.lit 50001) (.lit 200000)) ::
  .scalar (.store (.lit 50002) (.reg R.free)) ::
  .scalar (.store (.lit 50003) (.reg R.limit)) ::
  .scalar (.store (.lit 50004) (.lit 1)) ::
  before_202

def read_next : Code :=
  .branch ⟨.reg R.limit, .le, .lit 131072⟩ Label.bounded.bytes ::
  .scalar (.assign R.limit (.lit 131072)) ::
  .label Label.bounded.bytes ::
  bounded

def append_ext : Code :=
  .scalar (.store (.reg R.q) (.load (.reg R.p))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.load (.bin (.reg R.p) .sub (.lit 1)), .ne, .lit 0⟩ Label.append_ext.bytes ::
  .scalar (.store (.lit 75) (.lit 22)) ::
  .branch ⟨.reg R.left, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.free, .ge, .bin (.reg R.bound) .sub (.lit 1)⟩ Label.halt.bytes ::
  .scalar (.assign R.limit (.bin (.bin (.reg R.bound) .sub (.lit 2)) .sub (.reg R.free))) ::
  .branch ⟨.reg R.left, .ge, .reg R.limit⟩ Label.read_next.bytes ::
  .scalar (.assign R.limit (.reg R.left)) ::
  .label Label.read_next.bytes ::
  read_next

def extension : Code :=
  .branch ⟨.reg R.start, .eq, .reg R.stem⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.free) (.lit 0)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .scalar (.assign R.p (.load (.lit 1013))) ::
  .label Label.append_ext.bytes ::
  append_ext

def valid : Code :=
  .branch ⟨.reg R.free, .ge, .bin (.reg R.bound) .sub (.lit 2)⟩ Label.halt.bytes ::
  .scalar (.store (.reg R.q) (.reg R.ch)) ::
  .scalar (.store (.reg R.free) (.reg R.ch)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .scalar (.assign R.start (.bin (.reg R.start) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .jump Label.letter.bytes ::
  .label Label.extension.bytes ::
  extension

def letter : Code :=
  .branch ⟨.reg R.start, .ge, .reg R.last⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.start))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.extension.bytes ::
  .branch ⟨.reg R.start, .ge, .bin (.reg R.stem) .add (.lit 250)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 95⟩ Label.valid.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 122⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 97⟩ Label.valid.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 90⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .ge, .lit 65⟩ Label.valid.bytes ::
  .branch ⟨.reg R.start, .eq, .reg R.stem⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.halt.bytes ::
  .label Label.valid.bytes ::
  valid

def copy_name : Code :=
  .scalar (.assign R.stem (.reg R.start)) ::
  .label Label.letter.bytes ::
  letter

def directory : Code :=
  .branch ⟨.reg R.p, .eq, .reg R.name⟩ Label.copy_name.bytes ::
  .scalar (.store (.reg R.q) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .jump Label.directory.bytes ::
  .label Label.copy_name.bytes ::
  copy_name

def request : Code :=
  .scalar (.store (.lit 75) (.lit 26)) ::
  .scalar (.assign R.q (.lit 200000)) ::
  .scalar (.assign R.p (.reg R.path)) ::
  .label Label.directory.bytes ::
  directory

def requests : Code :=
  .branch ⟨.reg R.kind, .eq, .lit 5⟩ Label.halt.bytes ::
  .branch ⟨.reg R.w, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.w, .gt, .reg R.budget⟩ Label.halt.bytes ::
  .scalar (.assign R.start (.reg R.serial)) ::
  .scalar (.assign R.last (.bin (.reg R.serial) .add (.reg R.w))) ::
  .label Label.request.bytes ::
  request

def after_128 : Code :=
  .scalar (.assign R.code (.load (.bin (.reg R.base) .sub (.lit 2)))) ::
  .scalar (.assign R.w (.load (.bin (.reg R.base) .sub (.lit 1)))) ::
  .branch ⟨.reg R.code, .eq, .lit 0⟩ Label.resolved.bytes ::
  .branch ⟨.reg R.code, .eq, .lit 1⟩ Label.requests.bytes ::
  .branch ⟨.reg R.code, .gt, .lit 4⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.bin (.lit 21) .add (.reg R.code))) ::
  .jump Label.halt.bytes ::
  .label Label.requests.bytes ::
  requests

def before_128 : Code :=
  .scalar (.store (.lit 9999) (.lit 9)) ::
  after_128

def snapshot : Code :=
  .scalar (.store (.bin (.bin (.reg R.dst) .add (.reg R.p)) .sub (.lit 400000)) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.free⟩ Label.snapshot.bytes ::
  before_128

def indexed : Code :=
  .scalar (.assign R.p (.lit 400000)) ::
  .label Label.snapshot.bytes ::
  snapshot

def after_117 : Code :=
  .scalar (.store (.bin (.reg R.base) .sub (.lit 4)) (.load (.lit 12012))) ::
  .scalar (.assign R.dst (.reg R.base)) ::
  .branch ⟨.reg R.kind, .eq, .lit 5⟩ Label.indexed.bytes ::
  .scalar (.assign R.dst (.bin (.lit 16777216) .add (.lit 2700000))) ::
  .label Label.indexed.bytes ::
  indexed

def before_117 : Code :=
  .scalar (.store (.lit 9999) (.lit 1)) ::
  after_117

def resolve : Code :=
  .scalar (.store (.lit 75) (.lit 26)) ::
  .branch ⟨.reg R.free, .ge, .reg R.bound⟩ Label.halt.bytes ::
  before_117

def body_copy : Code :=
  .scalar (.store (.reg R.free) (.load (.reg R.p))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .bin (.lit 3500000) .add (.reg R.n)⟩ Label.body_copy.bytes ::
  .scalar (.store (.reg R.free) (.lit 0)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .scalar (.assign R.left (.bin (.reg R.budget) .sub (.reg R.n))) ::
  .label Label.resolve.bytes ::
  resolve

def stem_copy : Code :=
  .scalar (.store (.reg R.free) (.load (.reg R.p))) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.ext⟩ Label.stem_copy.bytes ::
  .scalar (.store (.reg R.free) (.lit 0)) ::
  .scalar (.assign R.free (.bin (.reg R.free) .add (.lit 1))) ::
  .scalar (.assign R.p (.lit 3500000)) ::
  .label Label.body_copy.bytes ::
  body_copy

def root_loaded : Code :=
  .scalar (.store (.lit 12004) (.lit 0)) ::
  .branch ⟨.reg R.ext, .eq, .lit 0⟩ Label.raw.bytes ::
  .scalar (.assign R.free (.lit 400000)) ::
  .scalar (.assign R.p (.reg R.name)) ::
  .label Label.stem_copy.bytes ::
  stem_copy

def check_root : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .bin (.lit 3500000) .add (.reg R.n)⟩ Label.check_root.bytes ::
  root_loaded

def after_80 : Code :=
  .scalar (.store (.lit 75) (.lit 64)) ::
  .branch ⟨.load (.lit 50005), .ne, .lit 1⟩ Label.halt.bytes ::
  .scalar (.store (.lit 75) (.lit 21)) ::
  .scalar (.assign R.n (.load (.lit 50006))) ::
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.lit 3500000)) ::
  .label Label.check_root.bytes ::
  check_root

def before_80 : Code :=
  .scalar (.store (.lit 9999) (.lit 20)) ::
  after_80

def read_root : Code :=
  .scalar (.store (.lit 50000) (.bin (.lit 1) .add (.load (.lit 79)))) ::
  .scalar (.store (.lit 50001) (.reg R.path)) ::
  .scalar (.store (.lit 50002) (.lit 3500000)) ::
  .scalar (.store (.lit 50003) (.lit 131072)) ::
  .scalar (.store (.lit 50004) (.lit 1)) ::
  before_80

def local_source : Code :=
  .scalar (.store (.lit 75) (.lit 97)) ::
  .branch ⟨.reg R.kind, .ne, .lit 4⟩ Label.read_root.bytes ::
  .branch ⟨.reg R.ext, .eq, .lit 0⟩ Label.halt.bytes ::
  .label Label.read_root.bytes ::
  read_root

def read_source : Code :=
  .branch ⟨.reg R.kind, .lt, .lit 6⟩ Label.local_source.bytes ::
  .scalar (.store (.lit 75) (.lit 647)) ::
  .branch ⟨.reg R.ext, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.kind, .gt, .lit 9⟩ Label.halt.bytes ::
  .jump Label.read_root.bytes ::
  .label Label.local_source.bytes ::
  local_source

def extension_found : Code :=
  .scalar (.assign R.ext (.bin (.reg R.p) .sub (.lit 5))) ::
  .label Label.read_source.bytes ::
  read_source

def suffix_test : Code :=
  .branch ⟨.load (.bin (.bin (.reg R.p) .sub (.lit 5)) .add (.reg R.i)), .ne,
    .load (.bin (.reg R.q) .add (.reg R.i))⟩ Label.read_source.bytes ::
  .scalar (.assign R.i (.bin (.reg R.i) .add (.lit 1))) ::
  .branch ⟨.reg R.i, .lt, .lit 5⟩ Label.suffix_test.bytes ::
  extension_found

def suffix_lookup : Code :=
  .scalar (.assign R.q (.load (.lit 1013))) ::
  .scalar (.assign R.i (.lit 0)) ::
  .label Label.suffix_test.bytes ::
  suffix_test

def suffix : Code :=
  .scalar (.assign R.ext (.lit 0)) ::
  .branch ⟨.reg R.p, .le, .bin (.reg R.name) .add (.lit 5)⟩ Label.read_source.bytes ::
  suffix_lookup

def advance : Code :=
  .branch ⟨.reg R.ch, .ne, .lit 47⟩ Label.scan.bytes ::
  .scalar (.assign R.name (.reg R.p)) ::
  .jump Label.scan.bytes ::
  .label Label.suffix.bytes ::
  suffix

def scan : Code :=
  .branch ⟨.reg R.p, .ge, .bin (.reg R.path) .add (.lit 4096)⟩ Label.halt.bytes ::
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.suffix.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  advance

def root_path : Code :=
  .scalar (.assign R.name (.reg R.path)) ::
  .scalar (.assign R.p (.reg R.path)) ::
  .label Label.scan.bytes ::
  scan

def setup : Code :=
  .branch ⟨.reg R.kind, .ne, .lit 5⟩ Label.root_path.bytes ::
  .scalar (.store (.lit 75) (.lit 26)) ::
  .scalar (.assign R.free (.load (.lit 78))) ::
  .branch ⟨.reg R.free, .le, .lit 400000⟩ Label.halt.bytes ::
  .jump Label.resolve.bytes ::
  .label Label.root_path.bytes ::
  root_path

def sealed_budget : Code :=
  .scalar (.assign R.budget (.lit 131072)) ::
  .scalar (.assign R.bound (.lit 793216)) ::
  .scalar (.store (.lit 12012) (.lit 131072)) ::
  .label Label.setup.bytes ::
  setup

def configure : Code :=
  .scalar (.assign R.budget (.lit 786432)) ::
  .scalar (.assign R.bound (.lit 2497152)) ::
  .scalar (.store (.lit 12012) (.lit 524288)) ::
  .branch ⟨.reg R.kind, .ne, .lit 5⟩ Label.setup.bytes ::
  sealed_budget

def arguments : Code :=
  .scalar (.assign R.path (.load (.lit 70))) ::
  .scalar (.assign R.kind (.load (.lit 71))) ::
  .scalar (.assign R.base (.bin (.lit 16777216) .add (.lit 524288))) ::
  .scalar (.assign R.serial (.bin (.lit 16777216) .add (.lit 1048576))) ::
  .scalar (.assign R.image (.bin (.lit 16777216) .add (.lit 2097152))) ::
  configure

def clear : Code :=
  .scalar (.store (.lit 8500000) (.lit 0)) ::
  .scalar (.store (.lit 12010) (.lit 0)) ::
  .scalar (.store (.lit 12011) (.lit 0)) ::
  .scalar (.store (.lit 12013) (.lit 0)) ::
  .scalar (.store (.lit 12014) (.lit 0)) ::
  arguments

def entry : Code :=
  .scalar (.store (.lit 72) (.lit 2800000)) ::
  .scalar (.store (.lit 73) (.lit 0)) ::
  .scalar (.store (.lit 74) (.lit 8)) ::
  .scalar (.store (.lit 75) (.lit 21)) ::
  .scalar (.store (.lit 76) (.lit 0)) ::
  .scalar (.store (.lit 77) (.lit 0)) ::
  clear

/-- The internal Sys compiler call is itself a jump target. -/
abbrev before_352 := internal
abbrev after_read_root := after_80

end B

def Label.cursor : Label → Code
  | .setup => B.setup
  | .root_path => B.root_path
  | .scan => B.scan
  | .suffix => B.suffix
  | .suffix_test => B.suffix_test
  | .read_source => B.read_source
  | .local_source => B.local_source
  | .read_root => B.read_root
  | .check_root => B.check_root
  | .stem_copy => B.stem_copy
  | .body_copy => B.body_copy
  | .resolve => B.resolve
  | .indexed => B.indexed
  | .snapshot => B.snapshot
  | .requests => B.requests
  | .request => B.request
  | .directory => B.directory
  | .copy_name => B.copy_name
  | .letter => B.letter
  | .valid => B.valid
  | .extension => B.extension
  | .append_ext => B.append_ext
  | .read_next => B.read_next
  | .bounded => B.bounded
  | .check_import => B.check_import
  | .resolved => B.resolved
  | .save => B.save
  | .normalized => B.normalized
  | .restore => B.restore
  | .jobs => B.jobs
  | .find_end => B.find_end
  | .split => B.split
  | .save_job => B.save_job
  | .assembled => B.assembled
  | .sealed => B.sealed
  | .program => B.program
  | .assemble_input => B.assemble_input
  | .save_plan => B.save_plan
  | .sys_text => B.sys_text
  | .assemble_output => B.assemble_output
  | .raw => B.raw
  | .compiler_input => B.compiler_input
  | .internal => B.internal
  | .compiled => B.compiled
  | .stage_rows => B.stage_rows
  | .stage_payload => B.stage_payload
  | .stage_table => B.stage_table
  | .install_payload => B.install_payload
  | .install_serial => B.install_serial
  | .final_image => B.final_image
  | .isa_copy => B.isa_copy
  | .choose => B.choose
  | .elf => B.elf
  | .copy_elf => B.copy_elf
  | .other => B.other
  | .serialized => B.serialized
  | .copy => B.copy
  | .isa => B.isa
  | .length => B.length
  | .size => B.size
  | .verify => B.verify
  | .term => B.term
  | .logic => B.logic
  | .failed => B.failed
  | .export_request => B.export_request
  | .record => B.record
  | .find_body => B.find_body
  | .found_body => B.found_body
  | .ascii => B.ascii
  | .insert => B.insert
  | .compare => B.compare
  | .shift => B.shift
  | .keep => B.keep
  | .emit_record => B.emit_record
  | .emit_name => B.emit_name
  | .emit_suffix => B.emit_suffix
  | .emit_ext => B.emit_ext
  | .emit_body => B.emit_body
  | .success => B.success
  | .halt => B.halt

/-- Zero-based command position in `B.entry`, not an ISA address. -/
def Label.index : Label → Nat
  | .setup => 23
  | .root_path => 29
  | .scan => 32
  | .suffix => 40
  | .suffix_test => 45
  | .read_source => 50
  | .local_source => 56
  | .read_root => 60
  | .check_root => 73
  | .stem_copy => 81
  | .body_copy => 89
  | .resolve => 97
  | .indexed => 105
  | .snapshot => 107
  | .requests => 119
  | .request => 125
  | .directory => 129
  | .copy_name => 135
  | .letter => 137
  | .valid => 150
  | .extension => 158
  | .append_ext => 164
  | .read_next => 175
  | .bounded => 178
  | .check_import => 193
  | .resolved => 201
  | .save => 207
  | .normalized => 216
  | .restore => 218
  | .jobs => 229
  | .find_end => 238
  | .split => 247
  | .save_job => 253
  | .assembled => 260
  | .sealed => 268
  | .program => 275
  | .assemble_input => 281
  | .save_plan => 297
  | .sys_text => 302
  | .assemble_output => 305
  | .raw => 311
  | .compiler_input => 315
  | .internal => 325
  | .compiled => 327
  | .stage_rows => 346
  | .stage_payload => 353
  | .stage_table => 360
  | .install_payload => 371
  | .install_serial => 381
  | .final_image => 390
  | .isa_copy => 393
  | .choose => 402
  | .elf => 406
  | .copy_elf => 414
  | .other => 425
  | .serialized => 428
  | .copy => 436
  | .isa => 441
  | .length => 444
  | .size => 449
  | .verify => 452
  | .term => 469
  | .logic => 473
  | .failed => 477
  | .export_request => 482
  | .record => 486
  | .find_body => 491
  | .found_body => 495
  | .ascii => 498
  | .insert => 503
  | .compare => 507
  | .shift => 513
  | .keep => 518
  | .emit_record => 527
  | .emit_name => 529
  | .emit_suffix => 536
  | .emit_ext => 538
  | .emit_body => 545
  | .success => 565
  | .halt => 567

set_option maxRecDepth 4096 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.HostedCompile
