import FormLang.Stage2.LinuxExecMachine
import FormLang.Stage2.LinuxSeedSource

/-!
# Linux ELF `_start` through the argument scan

Partial decoder and sequential Intel 64 projection (Intel SDM 253665-086US,
Vol. 2), stopping before the CALL at 0x155. As in LinuxExec, offsets are
relative to imageBase. RX is immutable and separate from ordinary translated
RAM. No signals, other agents, permission changes, MMIO or timing model.
We track only CF, ZF and DF. Faulting accesses have no successful step.
-/
namespace FormLang.Stage2.LinuxStart.Args
open Artifact (Bytes)
open Hardware MemoryAccess
open SysVLeaf (Gpr)
open Backend.X64 (leN)
open LinuxExec (State signed8 jump)
open LinuxSeed (verify slice)

inductive Op where
  | mov32 (r : Gpr) (imm : Nat)
  | storeI (disp imm : Nat)                 -- [R15+disp32], imm32 (qword)
  | argc                                    -- R8, [RSP]
  | cmpCount (imm : Nat)                    -- R8, imm8
  | ja (d : Int)
  | storeCount                              -- [R15], R8
  | zeroD                                   -- XOR EDX, EDX
  | cmpD                                    -- RDX, R8
  | je (d : Int)
  | pointer (disp : Nat)                    -- RSI, [RSP+RDX*8+disp8]
  | inc32 (r : Gpr)
  | storeAt (idx src : Gpr)                 -- [R15+idx*8], src
  | cmpC (imm : Nat)                        -- ECX, imm32
  | jae (d : Int)
  | movzx                                   -- EAX, byte [RSI]
  | incSI                                   -- INC RSI
  | testA                                   -- TEST EAX, EAX
  | jne (d : Int)
  | jmp (d : Int)
  deriving DecidableEq, Repr

/-- Decode all operands, restricting sign-extended data fields to
nonnegative values. Short branches include signed backward edges. -/
def decode : List Nat → Option (Op × Nat)
  | 0x41 :: 0xbf :: a :: b :: c :: d :: _ => some (.mov32 .r15 (leN [a,b,c,d]),6)
  | 0x49 :: 0xc7 :: 0x87 :: a :: b :: c :: d :: e :: f :: g :: h :: _ =>
    if d < 128 ∧ h < 128 then some (.storeI (leN [a,b,c,d]) (leN [e,f,g,h]),11) else none
  | 0x41 :: 0xbe :: a :: b :: c :: d :: _ => some (.mov32 .r14 (leN [a,b,c,d]),6)
  | 0x4c :: 0x8b :: 0x04 :: 0x24 :: _ => some (.argc,4)
  | 0x49 :: 0x83 :: 0xf8 :: i :: _ => if i < 128 then some (.cmpCount i,4) else none
  | 0x77 :: d :: _ => some (.ja (signed8 d.toUInt8),2)
  | 0x4d :: 0x89 :: 0x07 :: _ => some (.storeCount,3)
  | 0xb9 :: a :: b :: c :: d :: _ => some (.mov32 .rcx (leN [a,b,c,d]),5)
  | 0x31 :: 0xd2 :: _ => some (.zeroD,2)
  | 0x4c :: 0x39 :: 0xc2 :: _ => some (.cmpD,3)
  | 0x74 :: d :: _ => some (.je (signed8 d.toUInt8),2)
  | 0x48 :: 0x8b :: 0x74 :: 0xd4 :: i :: _ => if i < 128 then some (.pointer i,5) else none
  | 0xff :: 0xc2 :: _ => some (.inc32 .rdx,2)
  | 0x49 :: 0x89 :: 0x0c :: 0xd7 :: _ => some (.storeAt .rdx .rcx,4)
  | 0x81 :: 0xf9 :: a :: b :: c :: d :: _ => some (.cmpC (leN [a,b,c,d]),6)
  | 0x73 :: d :: _ => some (.jae (signed8 d.toUInt8),2)
  | 0x0f :: 0xb6 :: 0x06 :: _ => some (.movzx,3)
  | 0x48 :: 0xff :: 0xc6 :: _ => some (.incSI,3)
  | 0x49 :: 0x89 :: 0x04 :: 0xcf :: _ => some (.storeAt .rcx .rax,4)
  | 0xff :: 0xc1 :: _ => some (.inc32 .rcx,2)
  | 0x85 :: 0xc0 :: _ => some (.testA,2)
  | 0x75 :: d :: _ => some (.jne (signed8 d.toUInt8),2)
  | 0xeb :: d :: _ => some (.jmp (signed8 d.toUInt8),2)
  | _ => none

abbrev Code := List (Nat × Op × Nat)

def block : Nat → Nat → List Nat → Option Code
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | n+1, pc, b :: t => do
    let (op,len) ← decode (b :: t)
    guard (0 < len ∧ len ≤ t.length + 1)
    let rest ← block n (pc+len) ((b :: t).drop len)
    return (pc,op,len) :: rest

def image (bs : Bytes) := block 23 0x100 ((slice bs 0x100 85).map UInt8.toNat)

def fetch (bs : Bytes) (pc : Nat) := (image bs).bind (List.lookup pc)

def code : Code :=
  [(0x100,.mov32 .r15 0x10000000,6), (0x106,.storeI 0x200 1,11),
   (0x111,.mov32 .r14 0x2000000,6), (0x117,.argc,4), (0x11b,.cmpCount 32,4),
   (0x11f,.ja 76,2), (0x121,.storeCount,3), (0x124,.mov32 .rcx 100000,5),
   (0x129,.zeroD,2), (0x12b,.cmpD,3), (0x12e,.je 37,2), (0x130,.pointer 8,5),
   (0x135,.inc32 .rdx,2), (0x137,.storeAt .rdx .rcx,4), (0x13b,.cmpC 200000,6),
   (0x141,.jae 42,2), (0x143,.movzx,3), (0x146,.incSI,3),
   (0x149,.storeAt .rcx .rax,4), (0x14d,.inc32 .rcx,2), (0x14f,.testA,2),
   (0x151,.jne (-24),2), (0x153,.jmp (-42),2)]

variable {bs : Bytes} {env : Env} {x y z : State} {pc len next dst n m : Nat} {op : Op}

theorem decoded (ok : verify bs = true) : image bs = some code := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  unfold image
  rw [← LinuxSeed.slice_slice bs 0x100 624 0 85 (by decide), (LinuxSeed.sections file).launcher]
  decide +kernel

theorem fetched (ok : verify bs = true) (atPC : code.lookup pc = some (op,len)) :
    fetch bs pc = some (op,len) := by rw [fetch,decoded ok]; exact atPC

/-- INC with a dword destination wraps at 32 bits, clears the high half
of the register and preserves CF. -/
def inc32 (x : State) (r : Gpr) :=
  let v := ((x.reg r).toNat + 1) % 2^32
  (x.set r (UInt64.ofNat v)).setFlags x.cf (v = 0)

def incSI (x : State) :=
  let v := x.reg .rsi + 1
  (x.set .rsi v).setFlags x.cf (v == 0)

def indexed (x : State) (idx : Gpr) := ((x.reg .r15).toNat + 8*(x.reg idx).toNat) % 2^64

def read (env : Env) (fall : Nat) (x : State) (r : Gpr) (a width : Nat) :=
  (load env x.mem a width).toOption.map fun v => (fall,x.set r (UInt64.ofNat v))

def write (env : Env) (fall : Nat) (x : State) (a v : Nat) :=
  (store env x.mem a 8 v).toOption.map fun m => (fall,{x with mem := m})

def tick (env : Env) (pc len : Nat) (x : State) (op : Op) : Option (Nat × State) :=
  let fall := pc+len
  match op with
  | .mov32 r imm => some (fall,x.set r (UInt64.ofNat (imm % 2^32)))
  | .storeI disp imm => write env fall x (((x.reg .r15).toNat + disp) % 2^64) imm
  | .argc => read env fall x .r8 (x.reg .rsp).toNat 8
  | .cmpCount imm =>
    let v := (x.reg .r8).toNat
    some (fall,x.setFlags (v < imm) (v = imm))
  | .ja d => if !x.cf && !x.zf then jump fall d x else some (fall,x)
  | .storeCount => write env fall x (x.reg .r15).toNat (x.reg .r8).toNat
  | .zeroD => some (fall,(x.set .rdx 0).setFlags false true)
  | .cmpD =>
    let a := (x.reg .rdx).toNat
    let b := (x.reg .r8).toNat
    some (fall,x.setFlags (a < b) (a = b))
  | .je d => if x.zf then jump fall d x else some (fall,x)
  | .pointer disp => read env fall x .rsi
      (((x.reg .rsp).toNat + 8*(x.reg .rdx).toNat + disp) % 2^64) 8
  | .inc32 r => some (fall,inc32 x r)
  | .storeAt idx src => write env fall x (indexed x idx) (x.reg src).toNat
  | .cmpC imm =>
    let v := (x.reg .rcx).toNat % 2^32
    some (fall,x.setFlags (v < imm) (v = imm))
  | .jae d => if x.cf then some (fall,x) else jump fall d x
  | .movzx => read env fall x .rax (x.reg .rsi).toNat 1
  | .incSI => some (fall,incSI x)
  | .testA => some (fall,x.setFlags false ((x.reg .rax).toNat % 2^32 = 0))
  | .jne d => if x.zf then some (fall,x) else jump fall d x
  | .jmp d => jump fall d x

inductive Steps (bs : Bytes) (env : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc : Nat} {x : State} : Steps bs env pc x pc x 0
  | step {pc len next dst n : Nat} {x y z : State} {op : Op} : fetch bs pc = some (op,len) →
      tick env pc len x op = some (next,y) → Steps bs env next y dst z n →
      Steps bs env pc x dst z (n+1)

theorem one (ok : verify bs = true) (atPC : code.lookup pc = some (op,len))
    (t : tick env pc len x op = some (next,y)) : Steps bs env pc x next y 1 :=
  .step (fetched ok atPC) t .refl

theorem Steps.trans (a : Steps bs env pc x next y n) (b : Steps bs env next y dst z m) :
    Steps bs env pc x dst z (n+m) := by
  induction a with
  | refl => simpa using b
  | step f t _ ih => rw [Nat.add_right_comm]; exact .step f t (ih b)

theorem Steps.unique (a : Steps bs env pc x next y n) (b : Steps bs env pc x dst z n) :
    next = dst ∧ y = z := by
  induction a generalizing dst z with
  | refl => cases b; exact ⟨rfl,rfl⟩
  | step f t _ ih =>
    cases b with
    | step f' t' rest =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      exact ih rest

end FormLang.Stage2.LinuxStart.Args
