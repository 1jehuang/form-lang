import FormLang.Architecture.ServiceResidentMaskDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Enroll (jump prev)

/-- Only status and data INs have port operands in this window. -/
def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd || s.dx % 65536 == 0x3f8
  | _ => true

def slot (s : S) (off : Nat) := s.base.m.mem ((s.sp+off)%2^64) % 2^64

/-- Use the installed machine, including the upper bytes of RAX, mask
scratch and return slots. Model ZF where it is consumed. The CALL stops
at the idle entry after pushing its own successor, not after a fake RET. -/
def act (st d : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .call b n =>
    let p := (s.sp+2^64-8)%2^64
    {t with pc := jump t.pc b n, sp := p, base := s.base.setM p (t.pc%2^64)}
  | .nop => t
  | .status => {t with dx := s.bx % 2^32}
  | .input =>
    if s.dx % 65536 == 0x3fd then
      {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
    else {t with ax := Hello.sampled s.ax (d s.rx), rx := s.rx+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .testRx => {t with zf := (s.ax.toUInt8 &&& 1) == 0}
  | .limit => {t with si := 1000000}
  | .phase => {t with zf := s.cx % 2^32 == 0}
  | .dec =>
    let v := (s.si+2^32-1)%2^32
    {t with si := v, zf := v == 0}
  | .pop3 => {t with bx := slot s 0x58}
  | .pop5 => {t with bp := slot s 0x60}
  | .result => {t with ax := s.cx % 2^32}
  | .pop12 => {t with r12 := slot s 0x68}
  | .pop13 => {t with base := s.base.set 13 (slot s 0x70)}
  | .pop14 => {t with base := s.base.set 14 (slot s 0x78)}
  | .pop15 => {t with r15 := slot s 0x80}
  | .release =>
    let v := (s.sp+0x88)%2^64
    {t with sp := v, zf := v == 0}
  | .ret => {t with pc := s.base.m.mem s.sp % 2^64, sp := (s.sp+8)%2^64}
  | .clear => {t with cx := 0, zf := true}
  | .bump => {t with bp := (s.bp+1)%2^64, zf := (s.bp+1)%2^64 == 0}
  | .data => {t with dx := s.r12 % 2^32}
  | .store => {t with base := ServiceResidentPacked.store s.base (prev s.bp) s.ax.toUInt8}
  | .endPtr => {t with ax := (s.sp+0x40)%2^64}
  | .cmp => {t with zf := s.bp == s.ax}
  | .load => {t with bp := Enroll.maskAt s.base.m.mem ((s.sp+0x3e)%2^64)}
  | .copy => {t with cx := s.r15 % 2^32}
  | .invert => {t with cx := (s.cx % 2^32) ^^^ (2^32-1)}
  | .pin => {t with base := s.base.set 13 (s.bp % 2^32)}
  | .subset =>
    let v := (s.cx % 2^32) &&& (s.bp % 2^32)
    {t with cx := v, zf := v == 0}
  | .testMask => {t with zf := s.bp % 2^16 == 0}

/-- Logical obligations on actual operands, not extra runtime guards. -/
def Permit (s : S) : Op → Prop
  | .call .. | .pop3 | .pop5 | .pop12 | .pop13 | .pop14 | .pop15 | .load => s.sp = 0x11af90
  | .ret => s.sp = 0x11b018
  | .store => prev s.bp = 0x11afce ∨ prev s.bp = 0x11afcf
  | _ => True

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
