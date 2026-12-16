import FormLang.Architecture.ServiceResidentHelloDefs

/-! Fixed x86-64 instructions from the first MOV ECX to the nonce window
or the caller's return address. Branch displacements use the next PC. No
supply or fairness assumption. ZF is the only live flag in this window. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Hello
open ServicePilotWirePoll (Status)

def act (m : Prime.Mem) (st : Status) (op : Op) (len : Nat) (s : S) : S :=
  let t := {s with pc := s.pc+len}
  match op with
  | .limit => {t with cx := 1000000}
  | .jump => {t with pc := t.pc+16}
  | .nop => t
  | .testReady => {t with zf := (s.ax.toUInt8 &&& 0x20) == 0}
  | .hit => {t with pc := if s.zf then t.pc else t.pc+18}
  | .dec =>
    let v := (s.cx+2^32-1) % 2^32
    {t with cx := v, zf := v == 0}
  | .empty => {t with pc := if s.zf then t.pc+10 else t.pc}
  | .statusPort => {t with dx := 0x3fd}
  | .input => {t with ax := s.ax / 256 * 256 + (st s.reads).toNat, reads := s.reads+1}
  | .testError => {t with zf := (s.ax.toUInt8 &&& 0x1e) == 0}
  | .clean => {t with pc := if s.zf then t.pc-19 else t.pc}
  | .zero => {t with ax := 0, zf := true}
  | .ret => {t with pc := m s.sp, sp := (s.sp+8)%2^64}
  | .bump => {t with di := (s.di+1)%2^64, zf := (s.di+1)%2^64 == 0}
  | .dataPort => {t with dx := 0x3f8}
  | .load => {t with ax := (Prime.image m ((s.di+2^64-1)%2^64)).toNat}
  | .write => {t with sent := s.sent ++ [s.ax.toUInt8]}
  | .compare => {t with zf := s.di == 0x1007c7}
  | .again => {t with pc := if s.zf then t.pc else t.pc-59}

def port (s : S) : Op → Bool
  | .input => s.dx % 65536 == 0x3fd
  | .write => s.dx % 65536 == 0x3f8
  | _ => true

/-- Before the next byte. Previous volatile values may vary. -/
def beginAt (a : List UInt8) (i ax cx dx : Nat) (z : Bool) : S :=
  ⟨0x11e1e2,0x11b018,ax,cx,dx,0x1007c0+a.length,z,i,a⟩

def polling (a : List UInt8) (i k ax dx : Nat) (z : Bool) : S :=
  ⟨0x11e1f9,0x11b018,ax,k,dx,0x1007c0+a.length,z,i,a⟩

def writable (a : List UInt8) (i k ax : Nat) : S :=
  ⟨0x11e206,0x11b018,ax,k,0x3fd,0x1007c0+a.length,false,i,a⟩

def failed (a : List UInt8) (i k : Nat) : S :=
  ⟨0x1003da,0x11b020,0,k,0x3fd,0x1007c0+a.length,true,i,a⟩

def sentByte (a : List UInt8) (b : UInt8) (i k : Nat) (last : Bool) : S :=
  { beginAt (a ++ [b]) i b.toNat k 0x3f8 last with pc := if last then 0x11e21d else 0x11e1e2 }

end FormLang.Architecture.ServiceResidentWitnessElf.Hello
