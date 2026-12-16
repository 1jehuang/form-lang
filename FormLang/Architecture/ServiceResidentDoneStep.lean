import FormLang.Architecture.ServiceResidentDoneDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

open Enroll (jump prev)

/-- The status port is the only input in these two loops. -/
def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd
  | .output => s.dx % 65536 == 0x3f8
  | _ => true

def act (st : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .banner => {t with si := 0x1007ce}
  | .count => {t with si := 0x11b400}
  | .limit => {t with di := 1000000}
  | .nop => t
  | .testTx => {t with zf := (s.ax.toUInt8 &&& 0x20) == 0}
  | .dec =>
    let v := (s.di+2^32-1)%2^32
    {t with di := v, zf := v == 0}
  | .status => {t with dx := 0x3fd}
  | .input => {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .bump =>
    let v := (s.si+1)%2^64
    {t with si := v, zf := v == 0}
  | .data => {t with dx := 0x3f8}
  | .load => {t with ax := (Prime.image s.base.m.mem (prev s.si)).toNat}
  | .output => {t with sent := s.sent ++ [s.ax.toUInt8]}
  | .cmpBanner => {t with zf := s.si == 0x1007d2}
  | .cmpCount => {t with zf := s.si == 0x11b408}
  | .success => {t with cx := 1}

/-- A logical frame obligation, never used to turn an unsafe load into
an interpreter failure. -/
def Permit (s : S) : Op → Prop
  | .load => (0x1007ce ≤ prev s.si ∧ prev s.si < 0x1007d2) ∨
      (0x11b400 ≤ prev s.si ∧ prev s.si < 0x11b408)
  | _ => True

#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Done
