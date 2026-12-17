import FormLang.Stage2.NamedControlRun

/-! Resolved listing of `bootstrap/driver.form`, Linux seed slot 22. A label
names the suffix after it. The line-numbered cuts bracket port stores and
mark the successful write to word 64. `HostedDriverSource` checks the full
listing against the actual bytes, including branches outside normal mode. -/
namespace FormLang.Stage2.HostedDriver
open NamedControl

abbrev St := NamedScalar.State 20
abbrev Code := List (Cmd 20)

namespace R
abbrev p : Fin 20 := 0
abbrev q : Fin 20 := 1
abbrev id : Fin 20 := 2
abbrev ch : Fin 20 := 3
abbrev argc : Fin 20 := 4
abbrev arg : Fin 20 := 5
abbrev pos : Fin 20 := 6
abbrev req : Fin 20 := 7
abbrev kind : Fin 20 := 8
abbrev src : Fin 20 := 9
abbrev out : Fin 20 := 10
abbrev ref : Fin 20 := 11
abbrev mode : Fin 20 := 12
abbrev err : Fin 20 := 13
abbrev ptr : Fin 20 := 14
abbrev stop : Fin 20 := 15
abbrev n : Fin 20 := 16
abbrev width : Fin 20 := 17
abbrev log : Fin 20 := 18
abbrev last : Fin 20 := 19
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "p", octets% "q", octets% "id", octets% "ch",
   octets% "argc", octets% "arg", octets% "pos", octets% "req",
   octets% "kind", octets% "src", octets% "out", octets% "ref",
   octets% "mode", octets% "err", octets% "ptr", octets% "stop",
   octets% "n", octets% "width", octets% "log", octets% "last"]

inductive Label where
  | line | number | row | store | options
  | «next» | find_kind | «match» | compare | different
  | request_option | check_kind | cold_option | kit_options | release_arg
  | release_option | matched | «command» | positional | set_kind
  | have_kind | expect_kind | expect_ref | reference | operand
  | target | ready | commands | standard_kind | request
  | transport | normal | compile | rebuild | result
  | check_word | publish | scan_source | arrow | rebuilt
  | destination | scan_output | show | scale | decimal
  | digit | emit | newline | runtime | publish_release
  | build_profile | isa_prefix | publish_args | release | bootstrap
  | kit | cold_input | snapshot | package | exported
  | audit | success | help | usage | usage_lines
  | version | fail | term_error | «prefix» | single
  | line_out | audit_usage | request_usage | cold_usage | kit_usage
  | halt

def Label.bytes : Label → NamedParse.Bytes
  | .line => octets% "line"
  | .number => octets% "number"
  | .row => octets% "row"
  | .store => octets% "store"
  | .options => octets% "options"
  | .next => octets% "next"
  | .find_kind => octets% "find_kind"
  | .match => octets% "match"
  | .compare => octets% "compare"
  | .different => octets% "different"
  | .request_option => octets% "request_option"
  | .check_kind => octets% "check_kind"
  | .cold_option => octets% "cold_option"
  | .kit_options => octets% "kit_options"
  | .release_arg => octets% "release_arg"
  | .release_option => octets% "release_option"
  | .matched => octets% "matched"
  | .command => octets% "command"
  | .positional => octets% "positional"
  | .set_kind => octets% "set_kind"
  | .have_kind => octets% "have_kind"
  | .expect_kind => octets% "expect_kind"
  | .expect_ref => octets% "expect_ref"
  | .reference => octets% "reference"
  | .operand => octets% "operand"
  | .target => octets% "target"
  | .ready => octets% "ready"
  | .commands => octets% "commands"
  | .standard_kind => octets% "standard_kind"
  | .request => octets% "request"
  | .transport => octets% "transport"
  | .normal => octets% "normal"
  | .compile => octets% "compile"
  | .rebuild => octets% "rebuild"
  | .result => octets% "result"
  | .check_word => octets% "check_word"
  | .publish => octets% "publish"
  | .scan_source => octets% "scan_source"
  | .arrow => octets% "arrow"
  | .rebuilt => octets% "rebuilt"
  | .destination => octets% "destination"
  | .scan_output => octets% "scan_output"
  | .show => octets% "show"
  | .scale => octets% "scale"
  | .decimal => octets% "decimal"
  | .digit => octets% "digit"
  | .emit => octets% "emit"
  | .newline => octets% "newline"
  | .runtime => octets% "runtime"
  | .publish_release => octets% "publish_release"
  | .build_profile => octets% "build_profile"
  | .isa_prefix => octets% "isa_prefix"
  | .publish_args => octets% "publish_args"
  | .release => octets% "release"
  | .bootstrap => octets% "bootstrap"
  | .kit => octets% "kit"
  | .cold_input => octets% "cold_input"
  | .snapshot => octets% "snapshot"
  | .package => octets% "package"
  | .exported => octets% "exported"
  | .audit => octets% "audit"
  | .success => octets% "success"
  | .help => octets% "help"
  | .usage => octets% "usage"
  | .usage_lines => octets% "usage_lines"
  | .version => octets% "version"
  | .fail => octets% "fail"
  | .term_error => octets% "term_error"
  | .prefix => octets% "prefix"
  | .single => octets% "single"
  | .line_out => octets% "line_out"
  | .audit_usage => octets% "audit_usage"
  | .request_usage => octets% "request_usage"
  | .cold_usage => octets% "cold_usage"
  | .kit_usage => octets% "kit_usage"
  | .halt => octets% "halt"

namespace B

def halt : Code := []

def kit_usage : Code :=
  .scalar (.assign R.err (.lit 625)) ::
  .scalar (.assign R.stop (.lit 626)) ::
  .jump Label.line_out.bytes ::
  .label Label.halt.bytes ::
  halt

def cold_usage : Code :=
  .scalar (.assign R.err (.lit 640)) ::
  .jump Label.single.bytes ::
  .label Label.kit_usage.bytes ::
  kit_usage

def request_usage : Code :=
  .scalar (.assign R.err (.lit 646)) ::
  .jump Label.single.bytes ::
  .label Label.cold_usage.bytes ::
  cold_usage

def audit_usage : Code :=
  .scalar (.assign R.err (.lit 196)) ::
  .scalar (.assign R.stop (.lit 199)) ::
  .jump Label.line_out.bytes ::
  .label Label.request_usage.bytes ::
  request_usage

def after_508 : Code :=
  .scalar (.assign R.err (.bin (.reg R.err) .add (.lit 1))) ::
  .branch ⟨.reg R.err, .le, .reg R.stop⟩ Label.line_out.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 640⟩ Label.request_usage.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 626⟩ Label.cold_usage.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 199⟩ Label.kit_usage.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 167⟩ Label.audit_usage.bytes ::
  .branch ⟨.reg R.stop, .ne, .lit 19⟩ Label.halt.bytes ::
  .scalar (.assign R.err (.lit 167)) ::
  .scalar (.assign R.stop (.lit 167)) ::
  .jump Label.line_out.bytes ::
  .label Label.audit_usage.bytes ::
  audit_usage

def before_508 : Code :=
  .scalar (.store (.lit 9999) (.reg R.log)) ::
  after_508

def after_505 : Code :=
  .scalar (.store (.lit 9996) (.lit 3000)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_508

def before_505 : Code :=
  .scalar (.store (.lit 9999) (.reg R.log)) ::
  after_505

def line_out : Code :=
  .scalar (.store (.lit 9996) (.load (.bin (.lit 1000) .add (.reg R.err)))) ::
  .scalar (.store (.lit 9997) (.load (.bin (.lit 2000) .add (.reg R.err)))) ::
  before_505

def single : Code :=
  .scalar (.assign R.stop (.reg R.err)) ::
  .label Label.line_out.bytes ::
  line_out

def after_499 : Code :=
  .label Label.single.bytes ::
  single

def before_499 : Code :=
  .scalar (.store (.lit 9999) (.lit 3)) ::
  after_499

def after_496 : Code :=
  .scalar (.store (.lit 9996) (.lit 3001)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_499

def before_496 : Code :=
  .scalar (.store (.lit 9999) (.lit 3)) ::
  after_496

def after_493 : Code :=
  .scalar (.store (.lit 9996) (.load (.lit 12010))) ::
  .scalar (.store (.lit 9997) (.load (.lit 12011))) ::
  before_496

def before_493 : Code :=
  .scalar (.store (.lit 9999) (.lit 3)) ::
  after_493

def after_490 : Code :=
  .scalar (.store (.lit 9996) (.lit 3001)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_493

def before_490 : Code :=
  .scalar (.store (.lit 9999) (.lit 3)) ::
  after_490

def «prefix» : Code :=
  .scalar (.store (.lit 9996) (.load (.bin (.lit 1000) .add (.reg R.id)))) ::
  .scalar (.store (.lit 9997) (.load (.bin (.lit 2000) .add (.reg R.id)))) ::
  before_490

def term_error : Code :=
  .scalar (.assign R.id (.lit 59)) ::
  .label Label.prefix.bytes ::
  «prefix»

def fail : Code :=
  .scalar (.assign R.log (.lit 3)) ::
  .branch ⟨.reg R.err, .eq, .lit 60⟩ Label.term_error.bytes ::
  .branch ⟨.reg R.err, .ne, .lit 61⟩ Label.single.bytes ::
  .scalar (.assign R.id (.lit 140)) ::
  .jump Label.prefix.bytes ::
  .label Label.term_error.bytes ::
  term_error

def version : Code :=
  .branch ⟨.reg R.argc, .ne, .lit 2⟩ Label.usage.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .scalar (.assign R.err (.lit 15)) ::
  .scalar (.assign R.stop (.lit 15)) ::
  .jump Label.line_out.bytes ::
  .label Label.fail.bytes ::
  fail

def usage_lines : Code :=
  .scalar (.assign R.err (.lit 16)) ::
  .scalar (.assign R.stop (.lit 19)) ::
  .jump Label.line_out.bytes ::
  .label Label.version.bytes ::
  version

def usage : Code :=
  .scalar (.assign R.log (.lit 3)) ::
  .branch ⟨.load (.lit 64), .ne, .lit 0⟩ Label.usage_lines.bytes ::
  .scalar (.assign R.log (.lit 2)) ::
  .label Label.usage_lines.bytes ::
  usage_lines

def help : Code :=
  .branch ⟨.reg R.argc, .ne, .lit 2⟩ Label.usage.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .label Label.usage.bytes ::
  usage

def success : Code :=
  .scalar (.store (.lit 64) (.lit 0)) ::
  .jump Label.halt.bytes ::
  .label Label.help.bytes ::
  help

def after_449 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .scalar (.assign R.err (.lit 195)) ::
  .scalar (.assign R.stop (.reg R.err)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .jump Label.line_out.bytes ::
  .label Label.success.bytes ::
  success

def before_449 : Code :=
  .scalar (.store (.lit 9999) (.lit 32)) ::
  after_449

def audit : Code :=
  .branch ⟨.reg R.argc, .ne, .lit 2⟩ Label.usage.bytes ::
  before_449

def exported : Code :=
  .scalar (.assign R.err (.lit 648)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .jump Label.single.bytes ::
  .label Label.audit.bytes ::
  audit

def after_434 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .scalar (.assign R.err (.bin (.reg R.mode) .add (.lit 12))) ::
  .branch ⟨.reg R.mode, .ne, .lit 639⟩ Label.single.bytes ::
  .scalar (.assign R.err (.lit 641)) ::
  .jump Label.single.bytes ::
  .label Label.exported.bytes ::
  exported

def before_434 : Code :=
  .scalar (.store (.lit 9999) (.lit 41)) ::
  after_434

def package : Code := before_434

def snapshot : Code :=
  .branch ⟨.reg R.out, .ne, .lit 0⟩ Label.usage.bytes ::
  .label Label.package.bytes ::
  package

def cold_input : Code :=
  .scalar (.store (.lit 8812) (.lit 1)) ::
  .label Label.snapshot.bytes ::
  snapshot

def kit : Code :=
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.store (.lit 80) (.reg R.src)) ::
  .scalar (.store (.lit 81) (.lit 0)) ::
  .scalar (.store (.lit 8812) (.lit 0)) ::
  .branch ⟨.reg R.mode, .eq, .lit 639⟩ Label.cold_input.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 623⟩ Label.snapshot.bytes ::
  .branch ⟨.reg R.out, .eq, .lit 0⟩ Label.usage.bytes ::
  .scalar (.store (.lit 80) (.reg R.out)) ::
  .scalar (.store (.lit 81) (.reg R.src)) ::
  .jump Label.package.bytes ::
  .label Label.cold_input.bytes ::
  cold_input

def after_413 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .jump Label.success.bytes ::
  .label Label.kit.bytes ::
  kit

def before_413 : Code :=
  .scalar (.store (.lit 9999) (.lit 25)) ::
  after_413

def bootstrap : Code :=
  .scalar (.store (.lit 80) (.reg R.src)) ::
  before_413

def after_401 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .scalar (.assign R.err (.lit 165)) ::
  .scalar (.assign R.stop (.lit 165)) ::
  .branch ⟨.load (.lit 133), .eq, .lit 0⟩ Label.line_out.bytes ::
  .scalar (.assign R.stop (.lit 166)) ::
  .jump Label.line_out.bytes ::
  .label Label.bootstrap.bytes ::
  bootstrap

def before_401 : Code :=
  .scalar (.store (.lit 9999) (.lit 29)) ::
  after_401

def release : Code :=
  .branch ⟨.reg R.out, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 132), .eq, .lit 0⟩ Label.usage.bytes ::
  .scalar (.store (.lit 81) (.reg R.src)) ::
  before_401

def after_383 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  .scalar (.assign R.log (.lit 2)) ::
  .scalar (.assign R.err (.lit 548)) ::
  .branch ⟨.load (.lit 7726), .eq, .lit 0⟩ Label.single.bytes ::
  .scalar (.assign R.err (.lit 617)) ::
  .branch ⟨.load (.lit 7726), .eq, .lit 2⟩ Label.single.bytes ::
  .scalar (.assign R.err (.lit 578)) ::
  .scalar (.assign R.stop (.reg R.err)) ::
  .jump Label.line_out.bytes ::
  .label Label.release.bytes ::
  release

def before_383 : Code :=
  .scalar (.store (.lit 9999) (.lit 33)) ::
  after_383

def publish_args : Code :=
  .scalar (.store (.lit 81) (.reg R.src)) ::
  .scalar (.store (.lit 82) (.reg R.out)) ::
  before_383

def isa_prefix : Code :=
  .branch ⟨.load (.reg R.p), .ne, .load (.reg R.q)⟩ Label.fail.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .branch ⟨.load (.reg R.q), .ne, .lit 0⟩ Label.isa_prefix.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.fail.bytes ::
  .label Label.publish_args.bytes ::
  publish_args

def build_profile : Code :=
  .scalar (.assign R.p (.load (.lit 132))) ::
  .scalar (.assign R.q (.load (.lit 1608))) ::
  .scalar (.assign R.err (.lit 609)) ::
  .label Label.isa_prefix.bytes ::
  isa_prefix

def publish_release : Code :=
  .branch ⟨.reg R.out, .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 132), .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 133), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 134), .eq, .lit 0⟩ Label.usage.bytes ::
  .scalar (.store (.lit 7727) (.lit 0)) ::
  .branch ⟨.reg R.mode, .eq, .lit 138⟩ Label.publish_args.bytes ::
  .scalar (.store (.lit 7727) (.lit 1)) ::
  .branch ⟨.load (.lit 131), .ne, .lit 0⟩ Label.build_profile.bytes ::
  .scalar (.store (.lit 131) (.load (.lit 1070))) ::
  .label Label.build_profile.bytes ::
  build_profile

def after_354 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .jump Label.success.bytes ::
  .label Label.publish_release.bytes ::
  publish_release

def before_354 : Code :=
  .scalar (.store (.lit 9999) (.lit 34)) ::
  after_354

def runtime : Code :=
  .branch ⟨.reg R.out, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 132), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 133), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 134), .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 135), .eq, .lit 0⟩ Label.usage.bytes ::
  .scalar (.store (.lit 81) (.reg R.src)) ::
  before_354

def after_343 : Code :=
  .jump Label.halt.bytes ::
  .label Label.runtime.bytes ::
  runtime

def before_343 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_343

def newline : Code :=
  .scalar (.store (.lit 9996) (.lit 3000)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_343

def after_339 : Code :=
  .label Label.newline.bytes ::
  newline

def before_339 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_339

def after_336 : Code :=
  .scalar (.store (.lit 9996) (.load (.lit 1141))) ::
  .scalar (.store (.lit 9997) (.load (.lit 2141))) ::
  before_339

def before_336 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_336

def after_333 : Code :=
  .scalar (.store (.lit 9996) (.lit 3001)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_336

def before_333 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_333

def after_330 : Code :=
  .scalar (.store (.lit 9996) (.load (.bin (.lit 1009) .add (.reg R.kind)))) ::
  .scalar (.store (.lit 9997) (.load (.bin (.lit 2009) .add (.reg R.kind)))) ::
  before_333

def before_330 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_330

def emit : Code :=
  .scalar (.store (.reg R.p) (.reg R.ch)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.q, .gt, .lit 3030⟩ Label.decimal.bytes ::
  .scalar (.store (.reg R.p) (.lit 32)) ::
  .scalar (.store (.lit 9996) (.lit 3010)) ::
  .scalar (.store (.lit 9997) (.bin (.bin (.reg R.p) .sub (.lit 3010)) .add (.lit 1))) ::
  before_330

def digit : Code :=
  .branch ⟨.reg R.n, .lt, .reg R.width⟩ Label.emit.bytes ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.lit 1))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .sub (.reg R.width))) ::
  .jump Label.digit.bytes ::
  .label Label.emit.bytes ::
  emit

def decimal : Code :=
  .scalar (.assign R.q (.bin (.reg R.q) .sub (.lit 1))) ::
  .scalar (.assign R.width (.load (.reg R.q))) ::
  .scalar (.assign R.ch (.lit 48)) ::
  .label Label.digit.bytes ::
  digit

def scale : Code :=
  .scalar (.store (.reg R.q) (.reg R.width)) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .scalar (.assign R.id (.bin (.reg R.width) .add (.reg R.width))) ::
  .scalar (.assign R.width
    (.bin (.bin (.bin (.bin (.reg R.id) .add (.reg R.id)) .add (.reg R.id)) .add (.reg R.id)) .add (.reg R.id))) ::
  .branch ⟨.reg R.width, .le, .reg R.n⟩ Label.scale.bytes ::
  .scalar (.assign R.p (.lit 3010)) ::
  .scalar (.store (.reg R.p) (.lit 32)) ::
  .scalar (.store (.bin (.reg R.p) .add (.lit 1)) (.lit 40)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 2))) ::
  .label Label.decimal.bytes ::
  decimal

def after_298 : Code :=
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.newline.bytes ::
  .scalar (.assign R.n (.load (.lit 73))) ::
  .scalar (.assign R.q (.lit 3030)) ::
  .scalar (.assign R.width (.lit 1)) ::
  .label Label.scale.bytes ::
  scale

def before_298 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_298

def «show» : Code :=
  .scalar (.store (.lit 9997) (.bin (.reg R.p) .sub (.reg R.out))) ::
  before_298

def scan_output : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.show.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan_output.bytes ::
  .label Label.show.bytes ::
  «show»

def destination : Code :=
  .scalar (.store (.lit 9996) (.reg R.out)) ::
  .scalar (.assign R.p (.reg R.out)) ::
  .label Label.scan_output.bytes ::
  scan_output

def after_288 : Code :=
  .label Label.destination.bytes ::
  destination

def before_288 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_288

def after_285 : Code :=
  .scalar (.store (.lit 9996) (.lit 3001)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  before_288

def before_285 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_285

def rebuilt : Code :=
  .scalar (.store (.lit 9996) (.load (.lit 1068))) ::
  .scalar (.store (.lit 9997) (.load (.lit 2068))) ::
  before_285

def after_280 : Code :=
  .jump Label.destination.bytes ::
  .label Label.rebuilt.bytes ::
  rebuilt

def before_280 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_280

def after_277 : Code :=
  .scalar (.store (.lit 9996) (.lit 3001)) ::
  .scalar (.store (.lit 9997) (.lit 4)) ::
  before_280

def before_277 : Code :=
  .scalar (.store (.lit 9999) (.lit 2)) ::
  after_277

def arrow : Code :=
  .scalar (.store (.lit 9997) (.bin (.reg R.p) .sub (.reg R.src))) ::
  before_277

def scan_source : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.arrow.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan_source.bytes ::
  .label Label.arrow.bytes ::
  arrow

def after_266 : Code :=
  .branch ⟨.reg R.mode, .eq, .lit 5⟩ Label.exported.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.rebuilt.bytes ::
  .scalar (.store (.lit 9996) (.reg R.src)) ::
  .scalar (.assign R.p (.reg R.src)) ::
  .label Label.scan_source.bytes ::
  scan_source

def after_261 : Code :=
  .scalar (.assign R.err (.lit 63)) ::
  .branch ⟨.load (.lit 50005), .ne, .lit 1⟩ Label.fail.bytes ::
  .scalar (.store (.lit 64) (.lit 0)) ::
  after_266

def before_261 : Code :=
  .scalar (.store (.lit 9999) (.lit 20)) ::
  after_261

def publish : Code :=
  .scalar (.store (.lit 50000) (.reg R.mode)) ::
  .scalar (.store (.lit 50001) (.reg R.out)) ::
  .scalar (.store (.lit 50002) (.load (.lit 72))) ::
  .scalar (.store (.lit 50003) (.load (.lit 73))) ::
  .scalar (.store (.lit 50004) (.load (.lit 74))) ::
  before_261

def check_word : Code :=
  .branch ⟨.reg R.n, .eq, .lit 0⟩ Label.publish.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .load (.reg R.q)⟩ Label.fail.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .scalar (.assign R.n (.bin (.reg R.n) .sub (.reg R.width))) ::
  .jump Label.check_word.bytes ::
  .label Label.publish.bytes ::
  publish

def after_240 : Code :=
  .scalar (.assign R.err (.lit 62)) ::
  .branch ⟨.load (.lit 50005), .ne, .lit 1⟩ Label.fail.bytes ::
  .branch ⟨.load (.lit 50006), .ne, .load (.lit 73)⟩ Label.fail.bytes ::
  .scalar (.assign R.n (.load (.lit 73))) ::
  .scalar (.assign R.p (.load (.lit 72))) ::
  .scalar (.assign R.q (.lit 8000000)) ::
  .scalar (.assign R.width (.load (.lit 74))) ::
  .label Label.check_word.bytes ::
  check_word

def before_240 : Code :=
  .scalar (.store (.lit 9999) (.lit 20)) ::
  after_240

def result : Code :=
  .branch ⟨.reg R.ref, .eq, .lit 0⟩ Label.publish.bytes ::
  .scalar (.store (.lit 50000) (.lit 1)) ::
  .scalar (.store (.lit 50001) (.reg R.ref)) ::
  .scalar (.store (.lit 50002) (.lit 8000000)) ::
  .scalar (.store (.lit 50003) (.load (.lit 73))) ::
  .scalar (.store (.lit 50004) (.load (.lit 74))) ::
  before_240

def after_228 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.assign R.mode (.lit 4)) ::
  .label Label.result.bytes ::
  result

def before_228 : Code :=
  .scalar (.store (.lit 9999) (.lit 24)) ::
  after_228

def rebuild : Code :=
  .scalar (.assign R.out (.reg R.src)) ::
  before_228

def after_220 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 4⟩ Label.success.bytes ::
  .scalar (.assign R.mode (.lit 3)) ::
  .jump Label.result.bytes ::
  .label Label.rebuild.bytes ::
  rebuild

def before_220 : Code :=
  .scalar (.store (.lit 9999) (.lit 23)) ::
  after_220

def compile : Code :=
  .scalar (.store (.lit 70) (.reg R.src)) ::
  .scalar (.store (.lit 71) (.reg R.kind)) ::
  before_220

def normal : Code :=
  .branch ⟨.reg R.out, .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.compile.bytes ::
  .scalar (.assign R.kind (.lit 1)) ::
  .label Label.compile.bytes ::
  compile

def after_208 : Code :=
  .scalar (.assign R.err (.load (.lit 75))) ::
  .branch ⟨.reg R.err, .ne, .lit 0⟩ Label.fail.bytes ::
  .scalar (.assign R.mode (.lit 5)) ::
  .jump Label.publish.bytes ::
  .label Label.normal.bytes ::
  normal

def before_208 : Code :=
  .scalar (.store (.lit 9999) (.lit 23)) ::
  after_208

def transport : Code :=
  .scalar (.store (.lit 70) (.reg R.src)) ::
  .scalar (.store (.lit 71) (.bin (.reg R.kind) .add (.lit 5))) ::
  .scalar (.store (.lit 79) (.lit 1)) ::
  before_208

def request : Code :=
  .branch ⟨.reg R.out, .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.transport.bytes ::
  .scalar (.assign R.kind (.lit 1)) ::
  .label Label.transport.bytes ::
  transport

def standard_kind : Code :=
  .branch ⟨.reg R.mode, .eq, .lit 5⟩ Label.help.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 7⟩ Label.version.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 136⟩ Label.audit.bytes ::
  .branch ⟨.reg R.src, .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 137⟩ Label.runtime.bytes ::
  .branch ⟨.load (.lit 135), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 138⟩ Label.publish_release.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 139⟩ Label.publish_release.bytes ::
  .branch ⟨.load (.lit 134), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 9⟩ Label.release.bytes ::
  .branch ⟨.load (.lit 132), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 133), .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 0⟩ Label.normal.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 644⟩ Label.request.bytes ::
  .branch ⟨.reg R.mode, .ge, .lit 623⟩ Label.kit.bytes ::
  .branch ⟨.reg R.out, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.rebuild.bytes ::
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.mode, .eq, .lit 6⟩ Label.bootstrap.bytes ::
  .branch ⟨.reg R.mode, .ne, .lit 1⟩ Label.usage.bytes ::
  .scalar (.assign R.kind (.lit 4)) ::
  .jump Label.compile.bytes ::
  .label Label.request.bytes ::
  request

def commands : Code :=
  .branch ⟨.reg R.mode, .eq, .lit 644⟩ Label.standard_kind.bytes ::
  .branch ⟨.reg R.kind, .eq, .lit 4⟩ Label.usage.bytes ::
  .label Label.standard_kind.bytes ::
  standard_kind

def ready : Code :=
  .branch ⟨.reg R.req, .ne, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.load (.lit 131), .eq, .lit 0⟩ Label.commands.bytes ::
  .branch ⟨.reg R.mode, .ne, .lit 139⟩ Label.usage.bytes ::
  .label Label.commands.bytes ::
  commands

def target : Code :=
  .branch ⟨.reg R.out, .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.assign R.out (.reg R.arg)) ::
  .jump Label.next.bytes ::
  .label Label.ready.bytes ::
  ready

def operand : Code :=
  .branch ⟨.reg R.src, .ne, .lit 0⟩ Label.target.bytes ::
  .scalar (.assign R.src (.reg R.arg)) ::
  .jump Label.next.bytes ::
  .label Label.target.bytes ::
  target

def reference : Code :=
  .scalar (.assign R.ref (.reg R.arg)) ::
  .scalar (.assign R.req (.lit 0)) ::
  .jump Label.next.bytes ::
  .label Label.operand.bytes ::
  operand

def expect_ref : Code :=
  .branch ⟨.reg R.ref, .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.assign R.req (.lit 2)) ::
  .jump Label.next.bytes ::
  .label Label.reference.bytes ::
  reference

def expect_kind : Code :=
  .branch ⟨.reg R.kind, .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.assign R.req (.lit 1)) ::
  .jump Label.next.bytes ::
  .label Label.expect_ref.bytes ::
  expect_ref

def have_kind : Code :=
  .scalar (.assign R.req (.lit 0)) ::
  .jump Label.next.bytes ::
  .label Label.expect_kind.bytes ::
  expect_kind

def set_kind : Code :=
  .scalar (.assign R.kind (.bin (.reg R.id) .sub (.lit 9))) ::
  .branch ⟨.reg R.id, .ne, .lit 645⟩ Label.have_kind.bytes ::
  .scalar (.assign R.kind (.lit 4)) ::
  .label Label.have_kind.bytes ::
  have_kind

def positional : Code :=
  .scalar (.assign R.last (.lit 1)) ::
  .jump Label.next.bytes ::
  .label Label.set_kind.bytes ::
  set_kind

def «command» : Code :=
  .branch ⟨.reg R.mode, .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.assign R.mode (.reg R.id)) ::
  .jump Label.next.bytes ::
  .label Label.positional.bytes ::
  positional

def matched : Code :=
  .branch ⟨.reg R.req, .eq, .lit 1⟩ Label.set_kind.bytes ::
  .branch ⟨.reg R.id, .eq, .lit 2⟩ Label.expect_kind.bytes ::
  .branch ⟨.reg R.id, .eq, .lit 3⟩ Label.expect_ref.bytes ::
  .branch ⟨.reg R.id, .eq, .lit 8⟩ Label.positional.bytes ::
  .branch ⟨.reg R.id, .lt, .lit 131⟩ Label.command.bytes ::
  .branch ⟨.reg R.id, .le, .lit 135⟩ Label.release_option.bytes ::
  .label Label.command.bytes ::
  «command»

def release_option : Code :=
  .branch ⟨.load (.reg R.id), .ne, .lit 0⟩ Label.usage.bytes ::
  .scalar (.assign R.req (.reg R.id)) ::
  .jump Label.next.bytes ::
  .label Label.matched.bytes ::
  matched

def release_arg : Code :=
  .scalar (.store (.reg R.req) (.reg R.arg)) ::
  .scalar (.assign R.req (.lit 0)) ::
  .jump Label.next.bytes ::
  .label Label.release_option.bytes ::
  release_option

def kit_options : Code :=
  .scalar (.assign R.id (.lit 623)) ::
  .scalar (.assign R.stop (.lit 624)) ::
  .jump Label.match.bytes ::
  .label Label.release_arg.bytes ::
  release_arg

def cold_option : Code :=
  .scalar (.assign R.id (.lit 639)) ::
  .scalar (.assign R.stop (.lit 639)) ::
  .jump Label.match.bytes ::
  .label Label.kit_options.bytes ::
  kit_options

def check_kind : Code :=
  .scalar (.assign R.id (.lit 645)) ::
  .scalar (.assign R.stop (.reg R.id)) ::
  .jump Label.match.bytes ::
  .label Label.cold_option.bytes ::
  cold_option

def request_option : Code :=
  .scalar (.assign R.id (.lit 644)) ::
  .scalar (.assign R.stop (.reg R.id)) ::
  .jump Label.match.bytes ::
  .label Label.check_kind.bytes ::
  check_kind

def different : Code :=
  .scalar (.assign R.id (.bin (.reg R.id) .add (.lit 1))) ::
  .branch ⟨.reg R.id, .le, .reg R.stop⟩ Label.match.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 624⟩ Label.cold_option.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 639⟩ Label.request_option.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 12⟩ Label.check_kind.bytes ::
  .branch ⟨.reg R.stop, .eq, .lit 139⟩ Label.kit_options.bytes ::
  .branch ⟨.reg R.stop, .ne, .lit 9⟩ Label.usage.bytes ::
  .scalar (.assign R.id (.lit 131)) ::
  .scalar (.assign R.stop (.lit 139)) ::
  .jump Label.match.bytes ::
  .label Label.request_option.bytes ::
  request_option

def compare : Code :=
  .branch ⟨.load (.reg R.p), .ne, .load (.reg R.q)⟩ Label.different.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.matched.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 1))) ::
  .jump Label.compare.bytes ::
  .label Label.different.bytes ::
  different

def «match» : Code :=
  .scalar (.assign R.p (.reg R.arg)) ::
  .scalar (.assign R.q (.load (.bin (.lit 1000) .add (.reg R.id)))) ::
  .branch ⟨.reg R.q, .eq, .lit 0⟩ Label.different.bytes ::
  .label Label.compare.bytes ::
  compare

def find_kind : Code :=
  .scalar (.assign R.id (.lit 10)) ::
  .scalar (.assign R.stop (.lit 12)) ::
  .label Label.match.bytes ::
  «match»

def «next» : Code :=
  .branch ⟨.reg R.pos, .gt, .reg R.argc⟩ Label.ready.bytes ::
  .scalar (.assign R.arg (.load (.reg R.pos))) ::
  .scalar (.assign R.pos (.bin (.reg R.pos) .add (.lit 1))) ::
  .branch ⟨.load (.reg R.arg), .eq, .lit 0⟩ Label.usage.bytes ::
  .branch ⟨.reg R.req, .ge, .lit 131⟩ Label.release_arg.bytes ::
  .branch ⟨.reg R.req, .eq, .lit 2⟩ Label.reference.bytes ::
  .branch ⟨.reg R.req, .eq, .lit 1⟩ Label.find_kind.bytes ::
  .branch ⟨.reg R.last, .eq, .lit 1⟩ Label.operand.bytes ::
  .branch ⟨.load (.reg R.arg), .ne, .lit 45⟩ Label.operand.bytes ::
  .scalar (.assign R.id (.lit 1)) ::
  .scalar (.assign R.stop (.lit 9)) ::
  .jump Label.match.bytes ::
  .label Label.find_kind.bytes ::
  find_kind

def options : Code :=
  .scalar (.store (.lit 8814) (.bin (.reg R.p) .sub (.lit 300000))) ::
  .scalar (.assign R.argc (.load (.lit 0))) ::
  .scalar (.assign R.pos (.lit 2)) ::
  .scalar (.assign R.src (.lit 0)) ::
  .scalar (.assign R.out (.lit 0)) ::
  .scalar (.assign R.ref (.lit 0)) ::
  .scalar (.assign R.kind (.lit 0)) ::
  .scalar (.assign R.mode (.lit 0)) ::
  .scalar (.assign R.req (.lit 0)) ::
  .scalar (.assign R.last (.lit 0)) ::
  .scalar (.store (.lit 3000) (.lit 10)) ::
  .scalar (.store (.lit 3001) (.lit 32)) ::
  .scalar (.store (.lit 3002) (.lit 45)) ::
  .scalar (.store (.lit 3003) (.lit 62)) ::
  .scalar (.store (.lit 3004) (.lit 32)) ::
  .label Label.next.bytes ::
  «next»

def store : Code :=
  .scalar (.store (.bin (.lit 2000) .add (.reg R.id))
    (.bin (.reg R.p) .sub (.load (.bin (.lit 1000) .add (.reg R.id))))) ::
  .scalar (.store (.reg R.p) (.lit 0)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.line.bytes ::
  .label Label.options.bytes ::
  options

def row : Code :=
  .branch ⟨.reg R.p, .ge, .lit 332768⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .eq, .lit 10⟩ Label.store.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.row.bytes ::
  .label Label.store.bytes ::
  store

def number : Code :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .lt, .lit 48⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .gt, .lit 57⟩ Label.halt.bytes ::
  .scalar (.assign R.n (.bin (.reg R.id) .add (.reg R.id))) ::
  .scalar (.assign R.id
    (.bin (.bin (.bin (.bin (.bin (.bin (.reg R.n) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.n)) .add (.reg R.ch)) .sub (.lit 48))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .reg R.q⟩ Label.number.bytes ::
  .branch ⟨.reg R.id, .eq, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.load (.reg R.p), .ne, .lit 32⟩ Label.halt.bytes ::
  .branch ⟨.load (.bin (.lit 1000) .add (.reg R.id)), .ne, .lit 0⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.store (.bin (.lit 1000) .add (.reg R.id)) (.reg R.p)) ::
  .label Label.row.bytes ::
  row

def line : Code :=
  .branch ⟨.load (.reg R.p), .eq, .lit 0⟩ Label.options.bytes ::
  .branch ⟨.reg R.p, .gt, .lit 332763⟩ Label.halt.bytes ::
  .scalar (.assign R.id (.lit 0)) ::
  .scalar (.assign R.q (.bin (.reg R.p) .add (.lit 3))) ::
  .label Label.number.bytes ::
  number

def entry : Code :=
  .scalar (.store (.lit 64) (.lit 1)) ::
  .scalar (.assign R.p (.lit 300000)) ::
  .label Label.line.bytes ::
  line

end B

def Label.cursor : Label → Code
  | .line => B.line
  | .number => B.number
  | .row => B.row
  | .store => B.store
  | .options => B.options
  | .next => B.next
  | .find_kind => B.find_kind
  | .match => B.match
  | .compare => B.compare
  | .different => B.different
  | .request_option => B.request_option
  | .check_kind => B.check_kind
  | .cold_option => B.cold_option
  | .kit_options => B.kit_options
  | .release_arg => B.release_arg
  | .release_option => B.release_option
  | .matched => B.matched
  | .command => B.command
  | .positional => B.positional
  | .set_kind => B.set_kind
  | .have_kind => B.have_kind
  | .expect_kind => B.expect_kind
  | .expect_ref => B.expect_ref
  | .reference => B.reference
  | .operand => B.operand
  | .target => B.target
  | .ready => B.ready
  | .commands => B.commands
  | .standard_kind => B.standard_kind
  | .request => B.request
  | .transport => B.transport
  | .normal => B.normal
  | .compile => B.compile
  | .rebuild => B.rebuild
  | .result => B.result
  | .check_word => B.check_word
  | .publish => B.publish
  | .scan_source => B.scan_source
  | .arrow => B.arrow
  | .rebuilt => B.rebuilt
  | .destination => B.destination
  | .scan_output => B.scan_output
  | .show => B.show
  | .scale => B.scale
  | .decimal => B.decimal
  | .digit => B.digit
  | .emit => B.emit
  | .newline => B.newline
  | .runtime => B.runtime
  | .publish_release => B.publish_release
  | .build_profile => B.build_profile
  | .isa_prefix => B.isa_prefix
  | .publish_args => B.publish_args
  | .release => B.release
  | .bootstrap => B.bootstrap
  | .kit => B.kit
  | .cold_input => B.cold_input
  | .snapshot => B.snapshot
  | .package => B.package
  | .exported => B.exported
  | .audit => B.audit
  | .success => B.success
  | .help => B.help
  | .usage => B.usage
  | .usage_lines => B.usage_lines
  | .version => B.version
  | .fail => B.fail
  | .term_error => B.term_error
  | .prefix => B.prefix
  | .single => B.single
  | .line_out => B.line_out
  | .audit_usage => B.audit_usage
  | .request_usage => B.request_usage
  | .cold_usage => B.cold_usage
  | .kit_usage => B.kit_usage
  | .halt => B.halt

/-- Zero-based command position in `B.entry`, not an ISA address. -/
def Label.index : Label → Nat
  | .line => 2
  | .number => 7
  | .row => 20
  | .store => 26
  | .options => 31
  | .next => 47
  | .find_kind => 60
  | .match => 63
  | .compare => 67
  | .different => 73
  | .request_option => 84
  | .check_kind => 88
  | .cold_option => 92
  | .kit_options => 96
  | .release_arg => 100
  | .release_option => 104
  | .matched => 108
  | .command => 115
  | .positional => 119
  | .set_kind => 122
  | .have_kind => 126
  | .expect_kind => 129
  | .expect_ref => 133
  | .reference => 137
  | .operand => 141
  | .target => 145
  | .ready => 149
  | .commands => 153
  | .standard_kind => 156
  | .request => 180
  | .transport => 185
  | .normal => 194
  | .compile => 198
  | .rebuild => 207
  | .result => 213
  | .check_word => 228
  | .publish => 235
  | .scan_source => 249
  | .arrow => 253
  | .rebuilt => 260
  | .destination => 267
  | .scan_output => 270
  | .show => 274
  | .scale => 281
  | .decimal => 291
  | .digit => 295
  | .emit => 300
  | .newline => 317
  | .runtime => 322
  | .publish_release => 335
  | .build_profile => 347
  | .isa_prefix => 351
  | .publish_args => 357
  | .release => 372
  | .bootstrap => 388
  | .kit => 394
  | .cold_input => 406
  | .snapshot => 408
  | .package => 410
  | .exported => 420
  | .audit => 424
  | .success => 434
  | .help => 437
  | .usage => 440
  | .usage_lines => 444
  | .version => 448
  | .fail => 455
  | .term_error => 461
  | .prefix => 463
  | .single => 476
  | .line_out => 478
  | .audit_usage => 495
  | .request_usage => 499
  | .cold_usage => 502
  | .kit_usage => 505
  | .halt => 509

set_option maxRecDepth 4096 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.HostedDriver
