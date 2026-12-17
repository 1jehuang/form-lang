import FormLang.Stage2.HostPortGuestBranch
import FormLang.Stage2.HostPortRawABI
import FormLang.Stage2.LinuxPackBytes

/-!
# The launcher's reset and log instructions

Use the same decoded CMP, MOV, LEA, LODS, STOS and branch operands as
`LinuxPack`, but on `LinuxExec.State`: registers really wrap and **each**
data byte is translated separately. Extend that decoder only for the forms
it lacks. Offsets are in the immutable RX image, not an assembly listing.
Intel SDM 253665-086US, Vol. 2, long mode, sequential execution and the
same no-CET, no-asynchronous-event assumptions as `LinuxExec`. SYSCALL and
RET are *not* ordinary steps here. They use `Raw.Syscall` and `Request.ret`.
-/
namespace FormLang.Stage2.HostPort.CheckedIO
open Artifact (Bytes)
open LinuxSeed (slice verify)
open LinuxExec (State jump)
open Hardware MemoryAccess
open SysVLeaf (Gpr)

inductive Op where
  | basic (op : LinuxPack.Op)
  | movDIsp | subDIc | movSPdi | mov8dD | movDc
  | jrcxz (d : UInt8) | leaDI8 (d : UInt8) | movSIsp | addSPd
  deriving DecidableEq, Repr

def decode : List Nat → Option (Op × Nat)
  | 0x48 :: 0x81 :: 0xf9 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.basic (.cmpI 64 1 (Backend.X64.leN [a,b,c,d])),7) else none
  | 0x48 :: 0x89 :: 0xe7 :: _ => some (.movDIsp,3)
  | 0x48 :: 0x29 :: 0xcf :: _ => some (.subDIc,3)
  | 0x48 :: 0x89 :: 0xfc :: _ => some (.movSPdi,3)
  | 0x41 :: 0x89 :: 0xd0 :: _ => some (.mov8dD,3)
  | 0x89 :: 0xca :: _ => some (.movDc,2)
  | 0xe3 :: d :: _ => some (.jrcxz d.toUInt8,2)
  | 0x41 :: 0x8d :: 0x78 :: d :: _ => some (.leaDI8 d.toUInt8,4)
  | 0x48 :: 0x89 :: 0xe6 :: _ => some (.movSIsp,3)
  | 0x48 :: 0x39 :: 0xd0 :: _ => some (.basic (.cmpR 0 2),3)
  | 0x48 :: 0x01 :: 0xd4 :: _ => some (.addSPd,3)
  | bs => (LinuxPack.decode bs).map fun (op,n) => (.basic op,n)

abbrev Code := List (Nat × Op × Nat)

def block : Nat → Nat → List Nat → Option Code
  | _, _, [] => some []
  | 0, _, _ :: _ => none
  | fuel+1, pc, b :: bs => do
    let (op,n) ← decode (b :: bs)
    guard (0 < n ∧ n ≤ bs.length + 1)
    let rest ← block fuel (pc+n) ((b :: bs).drop n)
    return (pc,op,n) :: rest

def image (bs : Bytes) : Option Code := do
  let guards ← block 42 0x19c ((slice bs 0x19c 42).map UInt8.toNat)
  let io ← block 119 0x252 ((slice bs 0x252 119).map UInt8.toNat)
  return guards ++ io

/-- Relative displacements from the fall-through. Neither command can
skip the length check on an OS reply by treating SYSCALL as a service. -/
def code : Code :=
  [(0x19c,.basic (.cmpI 32 2 2),3), (0x19f,.basic (.jcc .below (-52)),2),
   (0x1a1,.basic (.cmpI 32 2 6),3), (0x1a4,.basic (.jcc .above (-57)),2),
   (0x1a6,.basic (.mov 3 0x100137e0),5), (0x1ab,.basic (.load 6 3 128),7),
   (0x1b2,.basic (.load 1 3 136),7), (0x1b9,.basic (.load 7 3 120),4),
   (0x1bd,.basic (.cmpI 32 2 3),3), (0x1c0,.basic (.jcc .belowEq 140),6),
   (0x252,.basic (.cmpI 64 1 0x20000),7), (0x259,.basic (.jcc .above (-242)),6),
   (0x25f,.basic (.cmpR 6 14),3), (0x262,.basic (.jcc .aboveEq (-251)),6),
   (0x268,.basic (.lea 0 6 1 1),4), (0x26c,.basic (.cmpR 0 14),3),
   (0x26f,.basic (.jcc .above (-264)),6), (0x275,.basic (.lea 6 15 6 8),4),
   (0x279,.movDIsp,3), (0x27c,.subDIc,3), (0x27f,.movSPdi,3),
   (0x282,.mov8dD,3), (0x285,.movDc,2), (0x287,.jrcxz 28,2),
   (0x289,.basic (.lods 8),2), (0x28b,.basic (.stos 1),1), (0x28c,.basic (.loop (-5)),2),
   (0x28e,.leaDI8 255,4), (0x292,.movSIsp,3), (0x295,.basic (.mov 0 1),5),
   (0x29a,.basic .syscall,2), (0x29c,.basic (.cmpR 0 2),3),
   (0x29f,.basic (.jcc .ne (-312)),6), (0x2a5,.addSPd,3), (0x2a8,.basic .ret,1),
   (0x2a9,.basic (.mov 7 0x18000000),5), (0x2ae,.basic (.mov 6 0x8000000),5),
   (0x2b3,.basic (.mov 2 4),5), (0x2b8,.basic (.mov 0 28),5), (0x2bd,.basic .syscall,2),
   (0x2bf,.basic (.test 0),3), (0x2c2,.basic (.jcc .ne (-347)),6), (0x2c8,.basic .ret,1)]

private theorem decoded :
    (do
      let guards ← block 42 0x19c ((slice (LinuxSeed.bytes LinuxSeed.launcher) 156 42).map UInt8.toNat)
      let io ← block 119 0x252 ((slice (LinuxSeed.bytes LinuxSeed.launcher) 338 119).map UInt8.toNat)
      return guards ++ io) = some code := by decide +kernel

theorem verified {bs : Bytes} (ok : verify bs = true) : image bs = some code := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  have pin := decoded
  rw [← (LinuxSeed.sections file).launcher,LinuxSeed.slice_slice _ _ _ _ _ (by decide),
    LinuxSeed.slice_slice _ _ _ _ _ (by decide)] at pin
  exact pin

def fetch (bs : Bytes) (pc : Nat) := (image bs).bind (List.lookup pc)

theorem fetched {bs pc op len} (ok : verify bs = true) (atPC : code.lookup pc = some (op,len)) :
    fetch bs pc = some (op,len) := by rw [fetch,verified ok]; exact atPC

private def gpr : Nat → Gpr
  | 0 => .rax | 1 => .rcx | 2 => .rdx | 3 => .rbx
  | 4 => .rsp | 5 => .rbp | 6 => .rsi | 7 => .rdi
  | 8 => .r8 | 9 => .r9 | 10 => .r10 | 11 => .r11
  | 12 => .r12 | 13 => .r13 | 14 => .r14 | _ => .r15

def cmp (x : State) (a b : Nat) := x.setFlags (a < b) (a = b)

def taken (x : State) : LinuxPack.Cond → Bool
  | .below => x.cf
  | .aboveEq => !x.cf
  | .eq => x.zf
  | .ne => !x.zf
  | .belowEq => x.cf || x.zf
  | .above => !x.cf && !x.zf

def subDIc (x : State) : State :=
  let a := x.reg .rdi
  let b := x.reg .rcx
  (x.set .rdi (a-b)).setFlags (a.toNat < b.toNat) (a-b == 0)

def addSPd (x : State) : State :=
  let (v,f) := IntegerControl.add64 (x.reg .rsp) (x.reg .rdx)
  (x.set .rsp v).setFlags f.cf f.zf

def advance (x : State) (r : Gpr) (stride : UInt64) :=
  if x.df then x.reg r - stride else x.reg r + stride

def tick (env : Env) (fall : Nat) (x : State) : Op → Option (Nat × State)
  | .basic (.cmpI bits r i) => some (fall,cmp x ((x.reg (gpr r)).toNat % 2^bits) i)
  | .basic (.cmpR l r) => some (fall,cmp x (x.reg (gpr l)).toNat (x.reg (gpr r)).toNat)
  | .basic (.test 0) => some (fall,x.test)
  | .basic (.jcc c d) => if taken x c then jump fall d x else some (fall,x)
  | .basic (.mov r i) => some (fall,x.set (gpr r) (UInt64.ofNat i))
  | .basic (.load d b disp) => do
    let a := (x.reg (gpr b) + UInt64.ofNat disp).toNat
    let v ← (load env x.mem a 8).toOption
    return (fall,x.set (gpr d) (UInt64.ofNat v))
  | .basic (.lea d b i scale) =>
    some (fall,x.set (gpr d) (x.reg (gpr b) + UInt64.ofNat scale * x.reg (gpr i)))
  | .movDIsp => some (fall,x.set .rdi (x.reg .rsp))
  | .subDIc => some (fall,subDIc x)
  | .movSPdi => some (fall,x.set .rsp (x.reg .rdi))
  | .mov8dD => some (fall,x.set .r8 (UInt64.ofNat ((x.reg .rdx).toNat % 2^32)))
  | .movDc => some (fall,x.set .rdx (UInt64.ofNat ((x.reg .rcx).toNat % 2^32)))
  | .jrcxz d => if x.reg .rcx == 0 then jump fall (LinuxExec.signed8 d) x else some (fall,x)
  | .basic (.lods 8) => do
    let v ← (load env x.mem (x.reg .rsi).toNat 8).toOption
    return (fall,(x.set .rax (UInt64.ofNat v)).set .rsi (advance x .rsi 8))
  | .basic (.stos 1) => do
    let m ← (MemoryAccess.store env x.mem (x.reg .rdi).toNat 1 (x.reg .rax).toNat).toOption
    return (fall,{x.set .rdi (advance x .rdi 1) with mem := m})
  | .basic (.loop d) =>
    let y := x.set .rcx (x.reg .rcx - 1)
    if y.reg .rcx == 0 then some (fall,y) else jump fall d y
  | .leaDI8 d =>
    let a := ((x.reg .r8).toNat + LinuxExec.signed8 d) % (2^32 : Int)
    some (fall,x.set .rdi (UInt64.ofNat a.toNat))
  | .movSIsp => some (fall,x.set .rsi (x.reg .rsp))
  | .addSPd => some (fall,addSPd x)
  | _ => none

inductive Steps (bs : Bytes) (env : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc x} : Steps bs env pc x pc x 0
  | step {pc x op len next y dst z n} : fetch bs pc = some (op,len) →
      tick env (pc+len) x op = some (next,y) → Steps bs env next y dst z n →
      Steps bs env pc x dst z (n+1)

variable {bs : Bytes} {env : Env} {pc j dst n m : Nat} {x y z : State}

theorem Steps.trans (a : Steps bs env pc x j y n) (b : Steps bs env j y dst z m) :
    Steps bs env pc x dst z (n+m) := by
  induction a with
  | refl => simpa using b
  | step f t _ ih => rw [Nat.add_right_comm]; exact .step f t (ih b)

theorem Steps.unique (a : Steps bs env pc x j y n) (b : Steps bs env pc x dst z n) :
    j = dst ∧ y = z := by
  induction a generalizing dst z with
  | refl => cases b; exact ⟨rfl,rfl⟩
  | step f t _ ih =>
    cases b with
    | step f' t' tail =>
      cases Option.some.inj (f.symm.trans f')
      cases Option.some.inj (t.symm.trans t')
      exact ih tail

end FormLang.Stage2.HostPort.CheckedIO
