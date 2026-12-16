import FormLang.Architecture.ServiceResidentNonceDefs
import FormLang.Architecture.ServiceResidentHelloSense

/-! COM1 shares the IN AL,DX instruction for the LSR and the data port.
Read the selected tape only, and advance its cursor at IN, not at MOV.
CMP reads the packed word from the same memory that received the stores. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce
open Backend.X64 ServiceResidentPacked
open ServicePilotWirePoll (Status)

def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd || s.dx % 65536 == 0x3f8
  | _ => true

def act (st d : Status) (op : Op) (len : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+len}
  match op with
  | .address => {t with di := 0x11b408}
  | .limit => {t with cx := 1000000}
  | .jump => {t with pc := t.pc+16}
  | .nop => t
  | .testReady => {t with zf := (s.ax.toUInt8 &&& 1) == 0}
  | .hit => {t with pc := if s.zf then t.pc else t.pc+17}
  | .dec =>
    let v := (s.cx+2^32-1) % 2^32
    {t with cx := v, zf := v == 0}
  | .empty => {t with pc := if s.zf then t.pc-54 else t.pc}
  | .statusPort => {t with dx := 0x3fd}
  | .input =>
    if s.dx % 65536 == 0x3fd then
      {t with ax := Hello.sampled s.ax (st s.reads), reads := s.reads+1}
    else {t with ax := Hello.sampled s.ax (d s.rx), rx := s.rx+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .clean => {t with pc := if s.zf then t.pc-19 else t.pc}
  | .error => {t with pc := t.pc-66}
  | .zero => {t with ax := 0, zf := true}
  | .ret => {t with pc := s.base.m.mem s.sp, sp := (s.sp+8)%2^64}
  | .bump => {t with di := (s.di+1)%2^64, zf := (s.di+1)%2^64 == 0}
  | .dataPort => {t with dx := 0x3f8}
  | .store => {t with base := store s.base ((s.di+2^64-1)%2^64) s.ax.toUInt8}
  | .compare => {t with zf := s.di == 0x11b410}
  | .again => {t with pc := if s.zf then t.pc else t.pc-57}
  | .inspect => {t with zf := s.base.m.mem (t.pc-0x2e5b) % 2^64 == 0}
  | .reject => {t with pc := if s.zf then t.pc-98 else t.pc}

def beginAt (x : XSt) (r i ax cx dx : Nat) (z : Bool) : S :=
  ⟨⟨0x11e222,0x11b018,ax,cx,dx,0x11b408+r,z,i,Hello.bytes⟩,x,r⟩

def polling (x : XSt) (r i k ax dx : Nat) (z : Bool) : S :=
  {beginAt x r i ax k dx z with pc := 0x11e239}

def readable (x : XSt) (r i k ax : Nat) : S :=
  {beginAt x r i ax k 0x3fd false with pc := 0x11e245}

def stored (x : XSt) (r i k ax : Nat) (b : UInt8) : S :=
  {beginAt (store x (0x11b408+r) b) (r+1) i (Hello.sampled ax b) k 0x3f8 (r+1 == 8) with
    pc := if r+1 = 8 then 0x11e25b else 0x11e222}

def failed (x : XSt) (r i k : Nat) : S :=
  ⟨⟨0x1003da,0x11b020,0,k,0x3fd,0x11b408+r,true,i,Hello.bytes⟩,x,r⟩

end FormLang.Architecture.ServiceResidentWitnessElf.Nonce
