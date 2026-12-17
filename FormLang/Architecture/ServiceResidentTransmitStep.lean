import FormLang.Architecture.ServiceResidentTransmitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Only the registers modified by this instruction window are shadowed.
The backing XSt retains actual memory, cache effects, ports and callee saves.
As in the preceding projections, only flags used for control are tracked. -/
structure Core where
  base : XSt
  cx : Nat
  si : Nat
  di : Nat
  r8 : Nat
  sent : List UInt8

structure S extends Core where
  pc : Nat
  reads : Nat
  ax : Nat
  dx : Nat
  zf : Bool

def point (c : Core) (pc reads ax dx : Nat) (zf : Bool) : S := ⟨c,pc,reads,ax,dx,zf⟩

def initial (v : XSt) (i : Nat) (out : List UInt8) : S :=
  point ⟨v,v.r 1,v.r 6,v.r 7,v.r 8,out⟩ 0x11e848 i (v.r 0) (v.r 2) v.zf

def machine (s : S) : XSt :=
  let reg := fun q => match q with
    | 0 => s.ax | 1 => s.cx | 2 => s.dx | 6 => s.si | 7 => s.di | 8 => s.r8
    | _ => s.base.r q
  {s.base with m := {s.base.m with reg}, zf := s.zf}

def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd
  | .output => s.dx % 65536 == 0x3f8
  | _ => true

open Enroll (jump prev)

def load (s : S) (a : Nat) : S :=
  {s with base := touch s.base a, ax := (Prime.image s.base.m.mem a).toNat}

def act (st : Status) (op : Op) (k : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+k}
  match op with
  | .jmp b n => {t with pc := jump t.pc b n}
  | .je b n => if s.zf then {t with pc := jump t.pc b n} else t
  | .jne b n => if s.zf then t else {t with pc := jump t.pc b n}
  | .nop => t
  | .nonce => {t with di := 0x11b408}
  | .number => {t with di := 0x11b400}
  | .limit => {t with cx := 1000000}
  | .limitDI => {t with di := 1000000}
  | .testTx => {t with zf := (s.ax.toUInt8 &&& 0x20) == 0}
  | .dec =>
    let v := (s.cx+2^32-1)%2^32
    {t with cx := v, zf := v == 0}
  | .decDI =>
    let v := (s.di+2^32-1)%2^32
    {t with di := v, zf := v == 0}
  | .status => {t with dx := s.base.r 3 % 2^32}
  | .input => {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .data => {t with dx := s.base.r 12 % 2^32}
  | .output => {t with sent := s.sent ++ [s.ax.toUInt8]}
  | .bumpDI => {t with di := (s.di+1)%2^64, zf := (s.di+1)%2^64 == 0}
  | .bumpSI => {t with si := (s.si+1)%2^64, zf := (s.si+1)%2^64 == 0}
  | .loadDI => load t (prev s.di)
  | .loadSI => load t (prev s.si)
  | .endNonce => {t with zf := s.di == 0x11b410}
  | .endNumber => {t with zf := s.di == 0x11b408}
  | .owner => {t with ax := s.base.r 5 % 2^32}
  | .tag => {t with ax := s.si % 2^32}
  | .value => {t with ax := s.r8 % 2^32}
  | .index => {t with cx := s.base.r 5}
  | .shift => {t with cx := (s.cx*16)%2^64, zf := (s.cx*16)%2^64 == 0}
  | .epoch => {t with si := (s.cx+0x11b800)%2^64}
  | .endEpoch => {t with r8 := (s.cx+0x11b808)%2^64}
  | .fuel => {t with si := (s.cx+0x11b808)%2^64}
  | .endFuel => {t with di := (s.cx+0x11b810)%2^64}
  | .compare8 => {t with zf := s.si == s.r8}
  | .compareDI => {t with zf := s.si == s.di}

/-- A proof obligation about an executed load, not an interpreter guard. -/
def Permit (s : S) : Op → Prop
  | .loadDI => Allowed s.base (prev s.di)
  | .loadSI => Allowed s.base (prev s.si)
  | _ => True

#print axioms machine
#print axioms act
#print axioms Permit

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
