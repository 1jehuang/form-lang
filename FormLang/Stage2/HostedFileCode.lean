import FormLang.Stage2.NamedControlRun

/-! Resolved commands and suffixes of the shipped slot 20 file service.
`HostedFileSource.source_parse` checks every command and label against
`bootstrap/files.form`. Label indices count commands, not ISA words. -/
namespace FormLang.Stage2.HostedFile
open NamedControl

abbrev St := NamedScalar.State 21
abbrev Cursor := List (Cmd 21)

namespace R
abbrev mode : Fin 21 := 0
abbrev path : Fin 21 := 1
abbrev data : Fin 21 := 2
abbrev size : Fin 21 := 3
abbrev width : Fin 21 := 4
abbrev name : Fin 21 := 5
abbrev p : Fin 21 := 6
abbrev q : Fin 21 := 7
abbrev ch : Fin 21 := 8
abbrev count : Fin 21 := 9
abbrev last : Fin 21 := 10
abbrev left : Fin 21 := 11
abbrev parent : Fin 21 := 12
abbrev fd : Fin 21 := 13
abbrev state : Fin 21 := 14
abbrev prior : Fin 21 := 15
abbrev dev : Fin 21 := 16
abbrev ino : Fin 21 := 17
abbrev created : Fin 21 := 18
abbrev stageDev : Fin 21 := 19
abbrev stageIno : Fin 21 := 20
end R

local macro "octets%" s:str : term => pure (Lean.quote (s.getString.toList.map Char.toNat))

def names : NamedParse.Names :=
  [octets% "mode", octets% "path", octets% "data", octets% "size",
   octets% "width", octets% "name", octets% "p", octets% "q",
   octets% "ch", octets% "count", octets% "last", octets% "left",
   octets% "parent", octets% "fd", octets% "state", octets% "prior",
   octets% "dev", octets% "ino", octets% "created", octets% "stageDev",
   octets% "stageIno"]

inductive Label where
  | pathname | scan | advance | path_end | pack_name
  | parent_path | pack_path | input_entry | measure | powers
  | divide | bit | shifted | measured | open_read
  | input_fd | read_error | narrow | check_data | check_word
  | pack_data | directory | old_entry | stage_name | hex
  | quotient | digits | high | low | pack_stage
  | stage_fd | chmod | readback | permissions | compare
  | stage_entry | recheck | rename | commit | success
  | abort_stage | cleanup | unlink | close_parent | descriptor_stat
  | inspect_stage | entry_stat | stat_call | absent | regular
  | stat_error | halt

def Label.bytes : Label → NamedParse.Bytes
  | .pathname => octets% "pathname"
  | .scan => octets% "scan"
  | .advance => octets% "advance"
  | .path_end => octets% "path_end"
  | .pack_name => octets% "pack_name"
  | .parent_path => octets% "parent_path"
  | .pack_path => octets% "pack_path"
  | .input_entry => octets% "input_entry"
  | .measure => octets% "measure"
  | .powers => octets% "powers"
  | .divide => octets% "divide"
  | .bit => octets% "bit"
  | .shifted => octets% "shifted"
  | .measured => octets% "measured"
  | .open_read => octets% "open_read"
  | .input_fd => octets% "input_fd"
  | .read_error => octets% "read_error"
  | .narrow => octets% "narrow"
  | .check_data => octets% "check_data"
  | .check_word => octets% "check_word"
  | .pack_data => octets% "pack_data"
  | .directory => octets% "directory"
  | .old_entry => octets% "old_entry"
  | .stage_name => octets% "stage_name"
  | .hex => octets% "hex"
  | .quotient => octets% "quotient"
  | .digits => octets% "digits"
  | .high => octets% "high"
  | .low => octets% "low"
  | .pack_stage => octets% "pack_stage"
  | .stage_fd => octets% "stage_fd"
  | .chmod => octets% "chmod"
  | .readback => octets% "readback"
  | .permissions => octets% "permissions"
  | .compare => octets% "compare"
  | .stage_entry => octets% "stage_entry"
  | .recheck => octets% "recheck"
  | .rename => octets% "rename"
  | .commit => octets% "commit"
  | .success => octets% "success"
  | .abort_stage => octets% "abort_stage"
  | .cleanup => octets% "cleanup"
  | .unlink => octets% "unlink"
  | .close_parent => octets% "close_parent"
  | .descriptor_stat => octets% "descriptor_stat"
  | .inspect_stage => octets% "inspect_stage"
  | .entry_stat => octets% "entry_stat"
  | .stat_call => octets% "stat_call"
  | .absent => octets% "absent"
  | .regular => octets% "regular"
  | .stat_error => octets% "stat_error"
  | .halt => octets% "halt"

namespace B

def halt : Cursor := []

def stat_error : Cursor :=
  .branch ⟨.reg R.state, .eq, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 2⟩ Label.read_error.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 3⟩ Label.close_parent.bytes ::
  .branch ⟨.reg R.state, .le, .lit 5⟩ Label.abort_stage.bytes ::
  .branch ⟨.reg R.state, .le, .lit 7⟩ Label.cleanup.bytes ::
  .jump Label.close_parent.bytes ::
  .label Label.halt.bytes ::
  halt

def stat_done : Cursor :=
  .branch ⟨.reg R.state, .eq, .lit 1⟩ Label.input_entry.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 2⟩ Label.input_fd.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 3⟩ Label.old_entry.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 4⟩ Label.stage_fd.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 5⟩ Label.readback.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 7⟩ Label.recheck.bytes ::
  .jump Label.stage_entry.bytes ::
  .label Label.stat_error.bytes ::
  stat_error

def check_mode : Cursor :=
  .branch ⟨.load (.lit 55000), .lt, .lit 32768⟩ Label.stat_error.bytes ::
  .branch ⟨.load (.lit 55000), .ge, .lit 36864⟩ Label.stat_error.bytes ::
  stat_done

def regular : Cursor :=
  .scalar (.store (.lit 9995) (.lit 55000)) ::
  .scalar (.store (.lit 9996) (.lit 54003)) ::
  .scalar (.store (.lit 9997) (.lit 1)) ::
  .scalar (.store (.lit 9998) (.lit 4)) ::
  .scalar (.store (.lit 9999) (.lit 6)) ::
  check_mode

def absent : Cursor :=
  .branch ⟨.reg R.state, .eq, .lit 3⟩ Label.stage_name.bytes ::
  .branch ⟨.reg R.state, .ne, .lit 7⟩ Label.stat_error.bytes ::
  .branch ⟨.reg R.prior, .eq, .lit 0⟩ Label.rename.bytes ::
  .jump Label.cleanup.bytes ::
  .label Label.regular.bytes ::
  regular

def stat_reply : Cursor :=
  .branch ⟨.load (.lit 9987), .eq, .lit 0⟩ Label.regular.bytes ::
  .branch ⟨.load (.lit 9987), .ne, .lit 18446744073709551614⟩ Label.stat_error.bytes ::
  .branch ⟨.reg R.state, .ne, .lit 1⟩ Label.absent.bytes ::
  .scalar (.store (.lit 50008) (.lit 1)) ::
  .jump Label.halt.bytes ::
  .label Label.absent.bytes ::
  absent

def stat_call : Cursor :=
  .scalar (.store (.lit 9999) (.lit 4)) ::
  stat_reply

def entry_stat : Cursor :=
  .scalar (.store (.lit 9980) (.lit 262)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9983) (.lit 268867456)) ::
  .scalar (.store (.lit 9984) (.lit 256)) ::
  .branch ⟨.reg R.mode, .ne, .lit 1⟩ Label.stat_call.bytes ::
  .scalar (.store (.lit 9984) (.lit 0)) ::
  .label Label.stat_call.bytes ::
  stat_call

def inspect_stage : Cursor :=
  .scalar (.store (.lit 9982) (.lit 268859456)) ::
  .label Label.entry_stat.bytes ::
  entry_stat

def descriptor_stat : Cursor :=
  .scalar (.store (.lit 9980) (.lit 5)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9982) (.lit 268867456)) ::
  .jump Label.stat_call.bytes ::
  .label Label.inspect_stage.bytes ::
  inspect_stage

def close_parent : Cursor :=
  .scalar (.store (.lit 9980) (.lit 3)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .jump Label.halt.bytes ::
  .label Label.descriptor_stat.bytes ::
  descriptor_stat

def unlink : Cursor :=
  .scalar (.store (.lit 9980) (.lit 263)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9982) (.lit 268859456)) ::
  .scalar (.store (.lit 9983) (.lit 0)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .label Label.close_parent.bytes ::
  close_parent

def cleanup : Cursor :=
  .branch ⟨.reg R.created, .eq, .lit 0⟩ Label.unlink.bytes ::
  .scalar (.assign R.state (.lit 8)) ::
  .jump Label.inspect_stage.bytes ::
  .label Label.unlink.bytes ::
  unlink

def abort_stage : Cursor :=
  .scalar (.store (.lit 9980) (.lit 3)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .label Label.cleanup.bytes ::
  cleanup

def success : Cursor :=
  .scalar (.store (.lit 50006) (.reg R.size)) ::
  .scalar (.store (.lit 50007) (.lit 0)) ::
  .scalar (.store (.lit 50005) (.lit 1)) ::
  .branch ⟨.reg R.mode, .le, .lit 2⟩ Label.halt.bytes ::
  .jump Label.close_parent.bytes ::
  .label Label.abort_stage.bytes ::
  abort_stage

def renamed : Cursor :=
  .branch ⟨.load (.lit 9987), .ne, .lit 0⟩ Label.cleanup.bytes ::
  .label Label.success.bytes ::
  success

def commit : Cursor :=
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9982) (.lit 268859456)) ::
  .scalar (.store (.lit 9983) (.reg R.parent)) ::
  .scalar (.store (.lit 9984) (.lit 268851456)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  renamed

def rename : Cursor :=
  .scalar (.store (.lit 50007) (.lit 11)) ::
  .scalar (.store (.lit 9980) (.lit 264)) ::
  .branch ⟨.reg R.mode, .ne, .lit 5⟩ Label.commit.bytes ::
  .scalar (.store (.lit 9980) (.lit 316)) ::
  .scalar (.store (.lit 9985) (.lit 1)) ::
  .label Label.commit.bytes ::
  commit

def recheck : Cursor :=
  .branch ⟨.reg R.prior, .eq, .lit 0⟩ Label.cleanup.bytes ::
  .branch ⟨.load (.lit 54000), .ne, .reg R.dev⟩ Label.cleanup.bytes ::
  .branch ⟨.load (.lit 54001), .ne, .reg R.ino⟩ Label.cleanup.bytes ::
  .label Label.rename.bytes ::
  rename

def stage_checked : Cursor :=
  .scalar (.assign R.state (.lit 7)) ::
  .scalar (.store (.lit 9982) (.lit 268851456)) ::
  .jump Label.entry_stat.bytes ::
  .label Label.recheck.bytes ::
  recheck

def stage_entry : Cursor :=
  .branch ⟨.load (.lit 54000), .ne, .reg R.stageDev⟩ Label.close_parent.bytes ::
  .branch ⟨.load (.lit 54001), .ne, .reg R.stageIno⟩ Label.close_parent.bytes ::
  .branch ⟨.reg R.state, .eq, .lit 8⟩ Label.unlink.bytes ::
  stage_checked

def stage_closed : Cursor :=
  .branch ⟨.load (.lit 9987), .ne, .lit 0⟩ Label.cleanup.bytes ::
  .scalar (.store (.lit 50007) (.lit 10)) ::
  .scalar (.assign R.state (.lit 6)) ::
  .jump Label.inspect_stage.bytes ::
  .label Label.stage_entry.bytes ::
  stage_entry

def close_stage : Cursor :=
  .scalar (.store (.lit 9980) (.lit 3)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  stage_closed

def compare : Cursor :=
  .branch ⟨.load (.bin (.lit 10000000) .add (.reg R.p)), .ne, .load (.bin (.lit 12000000) .add (.reg R.p))⟩ Label.abort_stage.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .le, .reg R.last⟩ Label.compare.bytes ::
  close_stage

def returned : Cursor :=
  .branch ⟨.load (.lit 9987), .ne, .reg R.size⟩ Label.abort_stage.bytes ::
  .scalar (.assign R.p (.lit 0)) ::
  .label Label.compare.bytes ::
  compare

def pread : Cursor :=
  .scalar (.store (.lit 9980) (.lit 17)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9982) (.lit 364435456)) ::
  .scalar (.store (.lit 9983) (.reg R.size)) ::
  .scalar (.store (.lit 9984) (.lit 0)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  returned

def permissions : Cursor :=
  .branch ⟨.load (.lit 55000), .ne, .reg R.q⟩ Label.abort_stage.bytes ::
  pread

def readback : Cursor :=
  .branch ⟨.load (.lit 54000), .ne, .reg R.stageDev⟩ Label.abort_stage.bytes ::
  .branch ⟨.load (.lit 54001), .ne, .reg R.stageIno⟩ Label.abort_stage.bytes ::
  .branch ⟨.load (.lit 54006), .ne, .reg R.size⟩ Label.abort_stage.bytes ::
  .scalar (.assign R.q (.lit 33152)) ::
  .branch ⟨.reg R.mode, .eq, .lit 3⟩ Label.permissions.bytes ::
  .scalar (.assign R.q (.lit 33216)) ::
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.permissions.bytes ::
  .scalar (.assign R.q (.lit 33188)) ::
  .label Label.permissions.bytes ::
  permissions

def synced : Cursor :=
  .scalar (.store (.lit 50007) (.lit 9)) ::
  .scalar (.assign R.state (.lit 5)) ::
  .jump Label.descriptor_stat.bytes ::
  .label Label.readback.bytes ::
  readback

def sync : Cursor :=
  .scalar (.store (.lit 9980) (.lit 74)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .branch ⟨.load (.lit 9987), .ne, .lit 0⟩ Label.abort_stage.bytes ::
  synced

def chmod : Cursor :=
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .branch ⟨.load (.lit 9987), .ne, .lit 0⟩ Label.abort_stage.bytes ::
  sync

def set_mode : Cursor :=
  .scalar (.store (.lit 9980) (.lit 91)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9982) (.lit 384)) ::
  .branch ⟨.reg R.mode, .eq, .lit 3⟩ Label.chmod.bytes ::
  .scalar (.store (.lit 9982) (.lit 448)) ::
  .branch ⟨.reg R.mode, .eq, .lit 4⟩ Label.chmod.bytes ::
  .scalar (.store (.lit 9982) (.lit 420)) ::
  .label Label.chmod.bytes ::
  chmod

def written : Cursor :=
  .branch ⟨.load (.lit 9987), .ne, .reg R.size⟩ Label.abort_stage.bytes ::
  set_mode

def write : Cursor :=
  .scalar (.store (.lit 9980) (.lit 1)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9982) (.lit 348435456)) ::
  .scalar (.store (.lit 9983) (.reg R.size)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  written

def stage_fd : Cursor :=
  .scalar (.assign R.created (.lit 1)) ::
  .scalar (.assign R.stageDev (.load (.lit 54000))) ::
  .scalar (.assign R.stageIno (.load (.lit 54001))) ::
  .scalar (.store (.lit 50007) (.lit 8)) ::
  write

def stage_opened : Cursor :=
  .scalar (.assign R.fd (.load (.lit 9987))) ::
  .branch ⟨.reg R.fd, .gt, .lit 2147483647⟩ Label.close_parent.bytes ::
  .scalar (.assign R.created (.lit 0)) ::
  .scalar (.assign R.state (.lit 4)) ::
  .jump Label.descriptor_stat.bytes ::
  .label Label.stage_fd.bytes ::
  stage_fd

def create : Cursor :=
  .scalar (.store (.lit 9980) (.lit 257)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9982) (.lit 268859456)) ::
  .scalar (.store (.lit 9983) (.lit 524482)) ::
  .scalar (.store (.lit 9984) (.lit 384)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  stage_opened

def pack_stage : Cursor :=
  .scalar (.store (.lit 9995) (.lit 53000)) ::
  .scalar (.store (.lit 9996) (.reg R.p)) ::
  .scalar (.store (.lit 9997) (.bin (.bin (.reg R.q) .sub (.reg R.p)) .add (.lit 1))) ::
  .scalar (.store (.lit 9998) (.lit 1)) ::
  .scalar (.store (.lit 9999) (.lit 5)) ::
  create

def hex_end : Cursor :=
  .scalar (.store (.reg R.q) (.lit 0)) ::
  .scalar (.assign R.p (.lit 56000)) ::
  .branch ⟨.load (.reg R.name), .ne, .lit 46⟩ Label.pack_stage.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .label Label.pack_stage.bytes ::
  pack_stage

def low : Cursor :=
  .scalar (.store (.reg R.q) (.bin (.reg R.left) .add (.lit 48))) ::
  .scalar (.store (.bin (.reg R.q) .add (.lit 1)) (.bin (.reg R.ch) .add (.lit 48))) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.lit 2))) ::
  .branch ⟨.reg R.p, .lt, .lit 55116⟩ Label.hex.bytes ::
  hex_end

def high : Cursor :=
  .branch ⟨.reg R.ch, .lt, .lit 10⟩ Label.low.bytes ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .add (.lit 39))) ::
  .label Label.low.bytes ::
  low

def digits : Cursor :=
  .branch ⟨.reg R.left, .lt, .lit 10⟩ Label.high.bytes ::
  .scalar (.assign R.left (.bin (.reg R.left) .add (.lit 39))) ::
  .label Label.high.bytes ::
  high

def quotient : Cursor :=
  .branch ⟨.reg R.ch, .lt, .lit 16⟩ Label.digits.bytes ::
  .scalar (.assign R.ch (.bin (.reg R.ch) .sub (.lit 16))) ::
  .scalar (.assign R.left (.bin (.reg R.left) .add (.lit 1))) ::
  .jump Label.quotient.bytes ::
  .label Label.digits.bytes ::
  digits

def hex : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .scalar (.assign R.left (.lit 0)) ::
  .label Label.quotient.bytes ::
  quotient

def stage_text : Cursor :=
  .scalar (.store (.lit 56000) (.lit 46)) ::
  .scalar (.store (.lit 56001) (.lit 97)) ::
  .scalar (.store (.lit 56002) (.lit 114)) ::
  .scalar (.store (.lit 56003) (.lit 116)) ::
  .scalar (.store (.lit 56004) (.lit 105)) ::
  .scalar (.store (.lit 56005) (.lit 102)) ::
  .scalar (.store (.lit 56006) (.lit 97)) ::
  .scalar (.store (.lit 56007) (.lit 99)) ::
  .scalar (.store (.lit 56008) (.lit 116)) ::
  .scalar (.store (.lit 56009) (.lit 45)) ::
  .scalar (.assign R.p (.lit 55100)) ::
  .scalar (.assign R.q (.lit 56010)) ::
  .label Label.hex.bytes ::
  hex

def random_reply : Cursor :=
  .branch ⟨.load (.lit 9987), .ne, .lit 16⟩ Label.close_parent.bytes ::
  .scalar (.store (.lit 9995) (.lit 55100)) ::
  .scalar (.store (.lit 9996) (.lit 55000)) ::
  .scalar (.store (.lit 9997) (.lit 16)) ::
  .scalar (.store (.lit 9998) (.lit 1)) ::
  .scalar (.store (.lit 9999) (.lit 6)) ::
  stage_text

def stage_name : Cursor :=
  .scalar (.store (.lit 50007) (.lit 7)) ::
  .scalar (.store (.lit 9980) (.lit 318)) ::
  .scalar (.store (.lit 9981) (.lit 268875456)) ::
  .scalar (.store (.lit 9982) (.lit 16)) ::
  .scalar (.store (.lit 9983) (.lit 0)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  random_reply

def old_entry : Cursor :=
  .branch ⟨.reg R.mode, .eq, .lit 5⟩ Label.close_parent.bytes ::
  .scalar (.assign R.prior (.lit 1)) ::
  .scalar (.assign R.dev (.load (.lit 54000))) ::
  .scalar (.assign R.ino (.load (.lit 54001))) ::
  .label Label.stage_name.bytes ::
  stage_name

def parent_opened : Cursor :=
  .scalar (.assign R.parent (.load (.lit 9987))) ::
  .branch ⟨.reg R.parent, .gt, .lit 2147483647⟩ Label.halt.bytes ::
  .scalar (.assign R.prior (.lit 0)) ::
  .scalar (.assign R.state (.lit 3)) ::
  .scalar (.store (.lit 9982) (.lit 268851456)) ::
  .jump Label.entry_stat.bytes ::
  .label Label.old_entry.bytes ::
  old_entry

def directory : Cursor :=
  .scalar (.store (.lit 50007) (.lit 6)) ::
  .scalar (.store (.lit 9980) (.lit 257)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9982) (.lit 268843456)) ::
  .scalar (.store (.lit 9983) (.lit 589824)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  parent_opened

def pack_data : Cursor :=
  .scalar (.store (.lit 9995) (.lit 10000000)) ::
  .scalar (.store (.lit 9996) (.reg R.data)) ::
  .scalar (.store (.lit 9997) (.reg R.count)) ::
  .scalar (.store (.lit 9998) (.reg R.width)) ::
  .scalar (.store (.lit 9999) (.lit 5)) ::
  .label Label.directory.bytes ::
  directory

def check_word : Cursor :=
  .branch ⟨.load (.reg R.p), .gt, .reg R.q⟩ Label.halt.bytes ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .branch ⟨.reg R.p, .lt, .bin (.reg R.data) .add (.reg R.count)⟩ Label.check_word.bytes ::
  .label Label.pack_data.bytes ::
  pack_data

def check_data : Cursor :=
  .scalar (.assign R.p (.reg R.data)) ::
  .label Label.check_word.bytes ::
  check_word

def narrow : Cursor :=
  .scalar (.store (.bin (.lit 10000000) .add (.reg R.last)) (.lit 0)) ::
  .scalar (.store (.bin (.lit 12000000) .add (.reg R.last)) (.lit 0)) ::
  .branch ⟨.reg R.count, .eq, .lit 0⟩ Label.directory.bytes ::
  .branch ⟨.reg R.width, .eq, .lit 8⟩ Label.pack_data.bytes ::
  .scalar (.assign R.q (.lit 255)) ::
  .branch ⟨.reg R.width, .eq, .lit 1⟩ Label.check_data.bytes ::
  .scalar (.assign R.q (.lit 4294967295)) ::
  .label Label.check_data.bytes ::
  check_data

def read_error : Cursor :=
  .scalar (.store (.lit 9980) (.lit 3)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .jump Label.halt.bytes ::
  .label Label.narrow.bytes ::
  narrow

def unpack_data : Cursor :=
  .scalar (.store (.lit 9995) (.reg R.data)) ::
  .scalar (.store (.lit 9996) (.lit 10000000)) ::
  .scalar (.store (.lit 9997) (.reg R.count)) ::
  .scalar (.store (.lit 9998) (.reg R.width)) ::
  .scalar (.store (.lit 9999) (.lit 6)) ::
  .jump Label.success.bytes ::
  .label Label.read_error.bytes ::
  read_error

def read_close : Cursor :=
  .scalar (.store (.lit 9980) (.lit 3)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .branch ⟨.load (.lit 9987), .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.reg R.count, .eq, .lit 0⟩ Label.success.bytes ::
  unpack_data

def read_bytes : Cursor :=
  .scalar (.store (.lit 9980) (.lit 0)) ::
  .scalar (.store (.lit 9981) (.reg R.fd)) ::
  .scalar (.store (.lit 9982) (.lit 348435456)) ::
  .scalar (.store (.lit 9983) (.bin (.reg R.size) .add (.lit 1))) ::
  .scalar (.store (.lit 9999) (.lit 4)) ::
  .branch ⟨.load (.lit 9987), .ne, .reg R.size⟩ Label.read_error.bytes ::
  read_close

def input_fd : Cursor :=
  .branch ⟨.load (.lit 54000), .ne, .reg R.dev⟩ Label.read_error.bytes ::
  .branch ⟨.load (.lit 54001), .ne, .reg R.ino⟩ Label.read_error.bytes ::
  .scalar (.store (.lit 50007) (.lit 5)) ::
  .branch ⟨.load (.lit 54006), .ne, .reg R.size⟩ Label.read_error.bytes ::
  read_bytes

def opened : Cursor :=
  .scalar (.assign R.fd (.load (.lit 9987))) ::
  .branch ⟨.reg R.fd, .gt, .lit 2147483647⟩ Label.halt.bytes ::
  .scalar (.assign R.state (.lit 2)) ::
  .jump Label.descriptor_stat.bytes ::
  .label Label.input_fd.bytes ::
  input_fd

def open_read : Cursor :=
  .scalar (.store (.lit 9999) (.lit 4)) ::
  opened

def read : Cursor :=
  .scalar (.store (.lit 50007) (.lit 4)) ::
  .scalar (.store (.lit 9980) (.lit 257)) ::
  .scalar (.store (.lit 9981) (.reg R.parent)) ::
  .scalar (.store (.lit 9982) (.lit 268843456)) ::
  .scalar (.store (.lit 9983) (.lit 526592)) ::
  .branch ⟨.reg R.mode, .eq, .lit 1⟩ Label.open_read.bytes ::
  .scalar (.store (.lit 9983) (.lit 657664)) ::
  .label Label.open_read.bytes ::
  open_read

def measured : Cursor :=
  .branch ⟨.reg R.left, .ne, .lit 0⟩ Label.halt.bytes ::
  .branch ⟨.bin (.reg R.data) .add (.reg R.count), .gt, .lit 10000000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.mode, .gt, .lit 2⟩ Label.narrow.bytes ::
  read

def shifted : Cursor :=
  .branch ⟨.load (.reg R.p), .ne, .lit 8⟩ Label.bit.bytes ::
  .scalar (.assign R.last (.reg R.count)) ::
  .jump Label.bit.bytes ::
  .label Label.measured.bytes ::
  measured

def pop : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .sub (.lit 1))) ::
  .scalar (.assign R.count (.bin (.reg R.count) .add (.reg R.count))) ::
  .branch ⟨.reg R.left, .lt, .load (.reg R.p)⟩ Label.shifted.bytes ::
  .scalar (.assign R.left (.bin (.reg R.left) .sub (.load (.reg R.p)))) ::
  .scalar (.assign R.count (.bin (.reg R.count) .add (.lit 1))) ::
  .label Label.shifted.bytes ::
  shifted

def bit : Cursor :=
  .branch ⟨.reg R.p, .eq, .lit 50020⟩ Label.measured.bytes ::
  pop

def divide : Cursor :=
  .scalar (.assign R.left (.reg R.size)) ::
  .scalar (.assign R.count (.lit 0)) ::
  .scalar (.assign R.last (.lit 0)) ::
  .label Label.bit.bytes ::
  bit

def powers : Cursor :=
  .branch ⟨.reg R.q, .gt, .reg R.size⟩ Label.divide.bytes ::
  .scalar (.store (.reg R.p) (.reg R.q)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .scalar (.assign R.q (.bin (.reg R.q) .add (.reg R.q))) ::
  .jump Label.powers.bytes ::
  .label Label.divide.bytes ::
  divide

def stack : Cursor :=
  .scalar (.assign R.p (.lit 50020)) ::
  .scalar (.assign R.q (.reg R.width)) ::
  .label Label.powers.bytes ::
  powers

def measure : Cursor :=
  .scalar (.store (.lit 50007) (.lit 3)) ::
  .branch ⟨.reg R.data, .lt, .lit 100000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.data, .ge, .lit 10000000⟩ Label.halt.bytes ::
  stack

def input_entry : Cursor :=
  .scalar (.assign R.dev (.load (.lit 54000))) ::
  .scalar (.assign R.ino (.load (.lit 54001))) ::
  .scalar (.store (.lit 50007) (.lit 5)) ::
  .branch ⟨.load (.lit 54006), .gt, .reg R.size⟩ Label.halt.bytes ::
  .scalar (.assign R.size (.load (.lit 54006))) ::
  .label Label.measure.bytes ::
  measure

def input : Cursor :=
  .scalar (.store (.lit 50007) (.lit 4)) ::
  .scalar (.assign R.state (.lit 1)) ::
  .scalar (.store (.lit 9982) (.lit 268843456)) ::
  .jump Label.entry_stat.bytes ::
  .label Label.input_entry.bytes ::
  input_entry

def dispatch : Cursor :=
  .scalar (.assign R.parent (.lit 18446744073709551516)) ::
  .branch ⟨.reg R.mode, .gt, .lit 2⟩ Label.measure.bytes ::
  input

def pack_path : Cursor :=
  .scalar (.store (.lit 9995) (.lit 51000)) ::
  .scalar (.store (.lit 9996) (.reg R.path)) ::
  .scalar (.store (.lit 9997) (.bin (.bin (.reg R.p) .sub (.reg R.path)) .add (.lit 1))) ::
  .scalar (.store (.lit 9998) (.lit 1)) ::
  .scalar (.store (.lit 9999) (.lit 5)) ::
  dispatch

def parent_path : Cursor :=
  .scalar (.store (.reg R.p) (.lit 0)) ::
  .scalar (.assign R.path (.lit 60000)) ::
  .label Label.pack_path.bytes ::
  pack_path

def name_saved : Cursor :=
  .scalar (.assign R.p (.bin (.bin (.lit 60000) .add (.reg R.name)) .sub (.reg R.path))) ::
  .branch ⟨.reg R.p, .ne, .lit 60000⟩ Label.parent_path.bytes ::
  .scalar (.store (.reg R.p) (.lit 46)) ::
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .label Label.parent_path.bytes ::
  parent_path

def pack_name : Cursor :=
  .scalar (.store (.lit 9995) (.lit 52000)) ::
  .scalar (.store (.lit 9996) (.reg R.name)) ::
  .scalar (.store (.lit 9997) (.bin (.bin (.reg R.p) .sub (.reg R.name)) .add (.lit 1))) ::
  .scalar (.store (.lit 9998) (.lit 1)) ::
  .scalar (.store (.lit 9999) (.lit 5)) ::
  name_saved

def dot_name : Cursor :=
  .branch ⟨.load (.reg R.name), .ne, .lit 46⟩ Label.pack_name.bytes ::
  .branch ⟨.reg R.p, .eq, .bin (.reg R.name) .add (.lit 1)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .ne, .bin (.reg R.name) .add (.lit 2)⟩ Label.pack_name.bytes ::
  .branch ⟨.load (.bin (.reg R.name) .add (.lit 1)), .eq, .lit 46⟩ Label.halt.bytes ::
  .label Label.pack_name.bytes ::
  pack_name

def path_end : Cursor :=
  .branch ⟨.reg R.p, .eq, .reg R.name⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .gt, .bin (.reg R.name) .add (.lit 255)⟩ Label.halt.bytes ::
  .branch ⟨.reg R.mode, .le, .lit 2⟩ Label.pack_path.bytes ::
  dot_name

def advance : Cursor :=
  .scalar (.assign R.p (.bin (.reg R.p) .add (.lit 1))) ::
  .jump Label.scan.bytes ::
  .label Label.path_end.bytes ::
  path_end

def copy_cell : Cursor :=
  .scalar (.store (.bin (.bin (.lit 60000) .add (.reg R.p)) .sub (.reg R.path)) (.reg R.ch)) ::
  .branch ⟨.reg R.ch, .ne, .lit 47⟩ Label.advance.bytes ::
  .scalar (.assign R.name (.bin (.reg R.p) .add (.lit 1))) ::
  .label Label.advance.bytes ::
  advance

def scan_cell : Cursor :=
  .scalar (.assign R.ch (.load (.reg R.p))) ::
  .branch ⟨.reg R.ch, .gt, .lit 255⟩ Label.halt.bytes ::
  .branch ⟨.reg R.ch, .eq, .lit 0⟩ Label.path_end.bytes ::
  copy_cell

def scan : Cursor :=
  .branch ⟨.reg R.p, .ge, .lit 10000000⟩ Label.halt.bytes ::
  .branch ⟨.reg R.p, .ge, .bin (.reg R.path) .add (.lit 4096)⟩ Label.halt.bytes ::
  scan_cell

def pathname : Cursor :=
  .scalar (.store (.lit 50007) (.lit 2)) ::
  .branch ⟨.reg R.path, .lt, .lit 100000⟩ Label.halt.bytes ::
  .scalar (.assign R.name (.reg R.path)) ::
  .scalar (.assign R.p (.reg R.path)) ::
  .label Label.scan.bytes ::
  scan

def guards : Cursor :=
  .branch ⟨.reg R.mode, .lt, .lit 1⟩ Label.halt.bytes ::
  .branch ⟨.reg R.mode, .gt, .lit 5⟩ Label.halt.bytes ::
  .branch ⟨.reg R.size, .gt, .lit 8388608⟩ Label.halt.bytes ::
  .branch ⟨.reg R.width, .eq, .lit 1⟩ Label.pathname.bytes ::
  .branch ⟨.reg R.width, .eq, .lit 4⟩ Label.pathname.bytes ::
  .branch ⟨.reg R.width, .ne, .lit 8⟩ Label.halt.bytes ::
  .label Label.pathname.bytes ::
  pathname

def entry : Cursor :=
  .scalar (.store (.lit 50005) (.lit 0)) ::
  .scalar (.store (.lit 50006) (.lit 0)) ::
  .scalar (.store (.lit 50007) (.lit 1)) ::
  .scalar (.store (.lit 50008) (.lit 0)) ::
  .scalar (.assign R.mode (.load (.lit 50000))) ::
  .scalar (.assign R.path (.load (.lit 50001))) ::
  .scalar (.assign R.data (.load (.lit 50002))) ::
  .scalar (.assign R.size (.load (.lit 50003))) ::
  .scalar (.assign R.width (.load (.lit 50004))) ::
  guards

end B

def Label.cursor : Label → Cursor
  | .pathname => B.pathname
  | .scan => B.scan
  | .advance => B.advance
  | .path_end => B.path_end
  | .pack_name => B.pack_name
  | .parent_path => B.parent_path
  | .pack_path => B.pack_path
  | .input_entry => B.input_entry
  | .measure => B.measure
  | .powers => B.powers
  | .divide => B.divide
  | .bit => B.bit
  | .shifted => B.shifted
  | .measured => B.measured
  | .open_read => B.open_read
  | .input_fd => B.input_fd
  | .read_error => B.read_error
  | .narrow => B.narrow
  | .check_data => B.check_data
  | .check_word => B.check_word
  | .pack_data => B.pack_data
  | .directory => B.directory
  | .old_entry => B.old_entry
  | .stage_name => B.stage_name
  | .hex => B.hex
  | .quotient => B.quotient
  | .digits => B.digits
  | .high => B.high
  | .low => B.low
  | .pack_stage => B.pack_stage
  | .stage_fd => B.stage_fd
  | .chmod => B.chmod
  | .readback => B.readback
  | .permissions => B.permissions
  | .compare => B.compare
  | .stage_entry => B.stage_entry
  | .recheck => B.recheck
  | .rename => B.rename
  | .commit => B.commit
  | .success => B.success
  | .abort_stage => B.abort_stage
  | .cleanup => B.cleanup
  | .unlink => B.unlink
  | .close_parent => B.close_parent
  | .descriptor_stat => B.descriptor_stat
  | .inspect_stage => B.inspect_stage
  | .entry_stat => B.entry_stat
  | .stat_call => B.stat_call
  | .absent => B.absent
  | .regular => B.regular
  | .stat_error => B.stat_error
  | .halt => B.halt

def Label.index : Label → Nat
  | .pathname => 15
  | .scan => 20
  | .advance => 29
  | .path_end => 32
  | .pack_name => 40
  | .parent_path => 50
  | .pack_path => 53
  | .input_entry => 65
  | .measure => 71
  | .powers => 77
  | .divide => 83
  | .bit => 87
  | .shifted => 94
  | .measured => 98
  | .open_read => 109
  | .input_fd => 115
  | .read_error => 137
  | .narrow => 142
  | .check_data => 150
  | .check_word => 152
  | .pack_data => 156
  | .directory => 162
  | .old_entry => 175
  | .stage_name => 180
  | .hex => 205
  | .quotient => 208
  | .digits => 213
  | .high => 216
  | .low => 219
  | .pack_stage => 229
  | .stage_fd => 246
  | .chmod => 264
  | .readback => 274
  | .permissions => 283
  | .compare => 293
  | .stage_entry => 304
  | .recheck => 311
  | .rename => 315
  | .commit => 321
  | .success => 328
  | .abort_stage => 334
  | .cleanup => 338
  | .unlink => 342
  | .close_parent => 348
  | .descriptor_stat => 353
  | .inspect_stage => 358
  | .entry_stat => 360
  | .stat_call => 367
  | .absent => 374
  | .regular => 379
  | .stat_error => 394
  | .halt => 401

set_option maxRecDepth 4096 in
theorem Label.anchor (l : Label) :
    B.entry = B.entry.take l.index ++ .label l.bytes :: l.cursor := by
  have atLine : B.entry.drop l.index = .label l.bytes :: l.cursor := by
    cases l <;> rfl
  rw [← atLine, List.take_append_drop]

end FormLang.Stage2.HostedFile
