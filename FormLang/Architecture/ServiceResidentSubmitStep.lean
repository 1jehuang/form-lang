import FormLang.Architecture.ServiceResidentSubmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Enroll (jump prev)
open Scrub.Low (byte)

def before (p k : Nat) := (p+2^64-k)%2^64

def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd || s.dx % 65536 == 0x3f8
  | _ => true

/-- The fixed live instruction projection. The CF/ZF values used by JA
come from the unsigned packet size comparison. BT consumes the actual
EBP mask. No loads are replaced with predicted row bytes or lengths. -/
def act (st d : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .jae b n => if s.cf then t else {t with pc := jump t.pc b n}
  | .ja b n => if s.cf || s.zf then t else {t with pc := jump t.pc b n}
  | .call b n =>
    let p := before s.sp 8
    {t with pc := jump t.pc b n, sp := p, base := s.base.setM p (t.pc%2^64)}
  | .nop => t
  | .initPtr => {t with di := 0x11c103}
  | .initFlag => {t with r10 := 0x600400}
  | .initId => {t with r9 := 0, zf := true, cf := false}
  | .bit => {t with cf := Enroll.testBit s.bp s.r9}
  | .tag => {t with zf := byte s.base (before s.di 3) == 0, cf := false}
  | .limit => {t with si := 1000000}
  | .status => {t with dx := s.bx % 2^32}
  | .data => {t with dx := s.r12 % 2^32}
  | .input =>
    if s.dx % 65536 == 0x3fd then
      {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
    else {t with ax := Hello.sampled s.ax (d s.rx), rx := s.rx+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0, cf := false}
  | .testRx => {t with zf := (s.ax.toUInt8 &&& 1) == 0, cf := false}
  | .dec =>
    let v := (s.si+2^32-1)%2^32
    {t with si := v, zf := v == 0, cf := s.si%2^32 == 0}
  | .low => {t with base := store s.base (before s.di 2) s.ax.toUInt8}
  | .high => {t with base := store s.base (prev s.di) s.ax.toUInt8}
  | .reload => {t with dx := byte s.base (before s.di 2)}
  | .widen => {t with ax := s.ax.toUInt8.toNat}
  | .shift => {t with ax := (s.ax * 256)%2^32}
  | .plus => {t with ax := (s.ax+s.dx)%2^32}
  | .compare => {t with zf := s.ax%2^32 == 268, cf := decide (s.ax%2^32 < 268)}
  | .zero => {t with zf := s.ax%2^32 == 0, cf := false}
  | .length => {t with r8 := s.ax%2^32}
  | .first => {t with r11 := s.di}
  | .bump => {t with r11 := (s.r11+1)%2^64}
  | .payload => {t with base := store s.base (prev s.r11) s.ax.toUInt8}
  | .endPtr => {t with ax := (s.di+s.r8)%2^64}
  | .donePtr => {t with zf := s.r11 == s.ax, cf := decide (s.r11 < s.ax)}
  | .publish => {t with base := store s.base (before s.di 3) 1}
  | .flag => {t with base := s.base.setM s.r10 1}
  | .nextId => {t with r9 := (s.r9+1)%2^32}
  | .nextFlag => {t with r10 := (s.r10+32)%2^64}
  | .nextPtr => {t with di := (s.di+271)%2^64}
  | .endId => {t with zf := s.r9%2^32 == 16, cf := decide (s.r9%2^32 < 16)}
  | .save => {t with base := s.base.set 14 (s.cx%2^32)}
  | .off => {t with si := 64}
  | .size => {t with di := 16}

/-- These obligations are proved at the executed sites. They do not
filter execution, including malformed input or busy slots. -/
def row (p : Nat) := 0x11c100 ≤ p ∧ p < 0x11d1f0

def Permit (s : S) : Op → Prop
  | .tag | .publish => row (before s.di 3)
  | .low | .reload => row (before s.di 2)
  | .high => row (prev s.di)
  | .payload => row (prev s.r11)
  | .flag => 0x600400 ≤ s.r10 ∧ s.r10 < 0x600600 ∧ s.r10 % 32 = 0
  | .call .. => s.sp = 0x11af90
  | _ => True

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
