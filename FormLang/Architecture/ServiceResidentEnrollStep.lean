import FormLang.Architecture.ServiceResidentEnrollDefs
import FormLang.Architecture.ServiceResidentEnrollReadback
import FormLang.Architecture.ServiceResidentEnrollOwners
import FormLang.Architecture.ServiceResidentHelloSense

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

open ServiceResidentPacked (store)

/-- Status and data tapes have independent indices. -/
def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd || s.dx % 65536 == 0x3f8
  | .output => s.dx % 65536 == 0x3f8
  | _ => true

def jump (pc : Nat) (back : Bool) (delta : Nat) := if back then pc-delta else pc+delta

def save (s : S) (off v : Nat) := s.base.setM ((s.sp+off)%2^64) (v%2^64)

def prev (r : Nat) := (r+2^64-1)%2^64

/-- The linked branches use only the indicated ZF results and BT's CF.
Other flag changes are not observed. Branch targets are relative to the
next instruction. The reachable PC and address ranges do not wrap. -/
def act (st d : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .jae n => if s.cf then t else {t with pc := t.pc+n}
  | .nop => t
  | .reserve =>
    let v := (s.sp+2^64-0x88)%2^64
    {t with sp := v, zf := v == 0}
  | .address => {t with di := (s.sp+0x3c)%2^64}
  | .limit => {t with cx := 1000000}
  | .testRx => {t with zf := (s.ax.toUInt8 &&& 1) == 0}
  | .testTx => {t with zf := (s.ax.toUInt8 &&& 0x20) == 0}
  | .dec =>
    let v := (s.cx+2^32-1)%2^32
    {t with cx := v, zf := v == 0}
  | .statusPort => {t with dx := 0x3fd}
  | .dataPort => {t with dx := 0x3f8}
  | .input =>
    if s.dx % 65536 == 0x3fd then
      {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
    else {t with ax := Hello.sampled s.ax (d s.rx), rx := s.rx+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .clear => {t with cx := 0, zf := true}
  | .release =>
    let v := (s.sp+0x88)%2^64
    {t with sp := v, zf := v == 0}
  | .result => {t with ax := s.cx % 2^32}
  | .ret => {t with pc := s.base.m.mem s.sp % 2^64, sp := (s.sp+8)%2^64}
  | .bumpDi => {t with di := (s.di+1)%2^64, zf := (s.di+1)%2^64 == 0}
  | .storeDi => {t with base := store s.base (prev s.di) s.ax.toUInt8}
  | .stopDi => {t with ax := (s.sp+0x3e)%2^64}
  | .cmpDi => {t with zf := s.di == s.ax}
  | .mask => {t with si := maskAt s.base.m.mem ((s.sp+0x3c)%2^64)}
  | .saveBP => {t with base := save s 0x60 s.bp}
  | .rows => {t with r10 := 0x11b808}
  | .index => {t with r9 := 0, zf := true}
  | .testMask => {t with zf := s.si % 2^16 == 0}
  | .bit => {t with cf := testBit s.si s.r9}
  | .address8 => {t with r8 := (s.r10+2^64-8)%2^64}
  | .loadBP => {t with bp := s.base.m.mem ((s.sp+0x60)%2^64) % 2^64}
  | .bump11 => {t with r11 := (s.r11+1)%2^64, zf := (s.r11+1)%2^64 == 0}
  | .store11 => {t with base := store s.base (prev s.r11) s.ax.toUInt8}
  | .cmp11 => {t with zf := s.r11 == s.bp}
  | .next => {t with r9 := (s.r9+1)%2^32, zf := (s.r9+1)%2^32 == 0}
  | .stride => {t with r10 := (s.r10+16)%2^64, zf := (s.r10+16)%2^64 == 0}
  | .endRows => {t with zf := s.r9 % 2^32 == 16}
  | .ready => {t with r8 := 0x1007c8}
  | .bump8 => {t with r8 := (s.r8+1)%2^64, zf := (s.r8+1)%2^64 == 0}
  | .store8 => {t with base := store s.base (prev s.r8) s.ax.toUInt8}
  | .copy => {t with r11 := s.r10}
  | .cmp8 => {t with zf := s.r8 == s.r10}
  | .end11 => {t with bp := (s.r10+8)%2^64}
  | .load => {t with ax := (Prime.image s.base.m.mem (prev s.r8)).toNat}
  | .output => {t with sent := s.sent ++ [s.ax.toUInt8]}
  | .cmpReady => {t with zf := s.r8 == 0x1007cd}
  | .echo => {t with r8 := 0x11b408}
  | .cmpEcho => {t with zf := s.r8 == 0x11b410}
  | .save13 => {t with base := save s 0x70 (s.base.r 13)}
  | .save14 => {t with base := save s 0x78 (s.base.r 14)}
  | .save3 => {t with base := save s 0x58 s.bx}
  | .status3 => {t with bx := 0x3fd}
  | .save12 => {t with base := save s 0x68 s.r12}
  | .data12 => {t with r12 := 0x3f8}
  | .save15 => {t with base := save s 0x80 s.r15}
  | .pin => {t with r15 := s.si % 2^32}
  | .addrBP => {t with bp := (s.sp+0x3e)%2^64}
  | .flag => {t with cx := 1}

#print axioms act

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
