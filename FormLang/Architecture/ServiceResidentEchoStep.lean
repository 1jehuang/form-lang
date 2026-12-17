import FormLang.Architecture.ServiceResidentEchoDefs
import FormLang.Architecture.ServiceResidentEchoMask

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Callee-saved and address registers are explicit because the reader
actually spills, modifies and restores RBP and R12. The live backing CPU
retains both memory and data-cache touches. The only flag used here is ZF. -/
structure Core where
  base : XSt
  sp : Nat
  bp : Nat
  si : Nat
  di : Nat
  r12 : Nat
  mask : Nat
  sent : List UInt8

structure S extends Core where
  pc : Nat
  reads : Nat
  rx : Nat
  ax : Nat
  cx : Nat
  dx : Nat
  zf : Bool

def point (c : Core) (pc i r ax cx dx : Nat) (zf : Bool) : S := ⟨c,pc,i,r,ax,cx,dx,zf⟩

def initial (v : XSt) (i r : Nat) (out : List UInt8) :=
  point ⟨v,v.r RSP,v.r 5,v.r 6,v.r 7,v.r 12,v.r 13,out⟩ 0x11ea31 i r
    (v.r 0) (v.r 1) (v.r 2) v.zf

def machine (s : S) : XSt :=
  let reg := fun q => match q with
    | 0 => s.ax | 1 => s.cx | 2 => s.dx | 4 => s.sp | 5 => s.bp | 6 => s.si | 7 => s.di
    | 12 => s.r12 | 13 => s.mask | _ => s.base.r q
  {s.base with m := {s.base.m with reg}, zf := s.zf}

open Enroll (jump prev)

def stack (s : S) (n : Nat) := (s.sp+n)%2^64
def pushAddr (s : S) := (s.sp+2^64-8)%2^64

def port (s : S) : Op → Bool
  | .input => s.dx%65536 == 0x3fd || s.dx%65536 == 0x3f8
  | _ => true

/-- Both IN encodings are the same opcode. The actual DX operand chooses
the tape and only the chosen cursor advances. -/
def readPort (st d : Status) (s : S) : S :=
  if s.dx%65536 == 0x3fd then
    {s with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
  else {s with ax := Hello.sampled s.ax (d s.rx), rx := s.rx+1}

def act (st d : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .nop => t
  | .destN => {t with di := stack s 64}
  | .endN => {t with si := stack s 72}
  | .limit => {t with cx := 1000000}
  | .status => {t with dx := 0x3fd}
  | .data => {t with dx := 0x3f8}
  | .input => readPort st d t
  | .error => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .ready => {t with zf := (s.ax.toUInt8 &&& 1) == 0}
  | .dec =>
    let v := (s.cx+2^32-1)%2^32
    {t with cx := v, zf := v == 0}
  | .bumpDI => {t with di := (s.di+1)%2^64, zf := (s.di+1)%2^64 == 0}
  | .storeDI => {t with base := put s.base (prev s.di) s.ax.toUInt8}
  | .cmpDI => {t with zf := s.di == s.si}
  | .fetchWord n =>
    let a := t.pc-n
    {t with base := touch s.base a, ax := s.base.m.mem a % 2^64}
  | .compare n =>
    let a := stack s n
    {t with base := touch s.base a, zf := (s.base.m.mem a % 2^64 == s.ax)}
  | .zero => {t with dx := 0, zf := true}
  | .eight => {t with si := 8}
  | .destO => {t with di := stack s 59}
  | .size => {t with si := 1}
  | .call b n =>
    {t with pc := jump t.pc b n, sp := pushAddr s, base := Issue.put s.base (pushAddr s) t.pc}
  | .down => {t with sp := (s.sp+2^64-40)%2^64, zf := (s.sp+2^64-40)%2^64 == 0}
  | .save12 => {t with base := Issue.put s.base (stack s 24) s.r12}
  | .end => {t with r12 := (s.di+s.si)%2^64}
  | .testLength => {t with zf := s.si == 0}
  | .saveBP => {t with base := Issue.put s.base (stack s 16) s.bp}
  | .mode => {t with si := s.dx%2^32}
  | .dest => {t with bp := s.di}
  | .idle => {t with zf := s.si%2^32 == 0}
  | .bumpBP => {t with bp := (s.bp+1)%2^64, zf := (s.bp+1)%2^64 == 0}
  | .clear => {t with si := 0, zf := true}
  | .storeBP => {t with base := put s.base (prev s.bp) s.ax.toUInt8}
  | .cmpBP => {t with zf := s.bp == s.r12}
  | .restoreBP =>
    let a := stack s 16
    {t with base := touch s.base a, bp := s.base.m.mem a % 2^64}
  | .restore12 =>
    let a := stack s 24
    {t with base := touch s.base a, r12 := s.base.m.mem a % 2^64}
  | .fail => {t with ax := 0, zf := true}
  | .one => {t with ax := 1}
  | .up => {t with sp := stack s 40, zf := stack s 40 == 0}
  | .ret => {t with pc := s.base.m.mem s.sp % 2^64, sp := stack s 8, base := touch s.base s.sp}
  | .testAX => {t with zf := s.ax%2^32 == 0}
  | .compareOwner =>
    let a := stack s 59
    {t with base := touch s.base a, zf := (s.bp%256 == byte s.base a)}
  | .owner => {t with cx := s.bp%2^32}
  | .shift =>
    let v := s.ax*2^(s.cx%32)%2^32
    {t with ax := v, zf := if s.cx%32 == 0 then s.zf else v == 0}
  | .invert => {t with ax := complement (s.ax%2^32)}
  | .remove =>
    let v := update s.mask s.ax
    {t with mask := v, zf := (v%2^16 == 0)}

/-- Obligations about the actual operand addresses, not interpreter guards. -/
def Permit (s : S) (k : Nat) : Op → Prop
  | .call .. => pushAddr s = 0x11af88
  | .ret => s.sp = 0x11af88
  | .saveBP | .restoreBP => stack s 16 = 0x11af70
  | .save12 | .restore12 => stack s 24 = 0x11af78
  | .storeDI => 0x11afd0 ≤ prev s.di ∧ prev s.di < 0x11afd8
  | .storeBP => (0x11afd8 ≤ prev s.bp ∧ prev s.bp < 0x11afe0) ∨ prev s.bp = 0x11afcb
  | .fetchWord n => s.pc+k-n = 0x11b408 ∨ s.pc+k-n = 0x11b400
  | .compare n => stack s n = 0x11afd0 ∨ stack s n = 0x11afd8
  | .compareOwner => stack s 59 = 0x11afcb
  | _ => True

#print axioms initial
#print axioms machine
#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
