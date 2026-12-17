import FormLang.Stage2.LinuxStartTextImage
import FormLang.Stage2.HostPortSteps

/-! Partial Intel 64 decoder and sequential steps for the startup resource
call (Intel SDM 253665-086US, Vol. 2). Fetches and aligned RX reads share
one immutable image. The CALL, MOVSQ destination, envp store and RET use
ordinary translated memory and can fail. As in LinuxExec there is no CET,
asynchronous execution, mutable mapping, MMIO or cycle model. REP counts
one step per qword, or one step for a zero count with no memory access. -/
namespace FormLang.Stage2.LinuxStart.Text
open Artifact (Bytes)
open LinuxSeed (verify slice)
open LinuxExec (State)
open Hardware MemoryAccess
open SysVLeaf (Gpr)
open Backend.X64 (leN rel4)

inductive Op where
  | call (d : Int)
  | absolute (r : Gpr) (addr : Nat)
  | movEdi (imm : UInt32)
  | movsq
  | lea (disp : Nat)
  | save (disp : Nat)
  | ret
  deriving DecidableEq, Repr

/-- E8 uses signed rel32. Admit only nonnegative sign-extended displacements
for absolute loads, the RSP + 8*R8 LEA, and the R15-relative store. -/
def decode : List Nat → Option (Op × Nat)
  | 0xe8 :: t => (rel4 t).map fun d => (.call d,5)
  | 0x48 :: 0x8b :: 0x34 :: 0x25 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.absolute .rsi (leN [a,b,c,d]),8) else none
  | 0x48 :: 0x8b :: 0x0c :: 0x25 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.absolute .rcx (leN [a,b,c,d]),8) else none
  | 0xbf :: a :: b :: c :: d :: _ => some (.movEdi (UInt32.ofNat (leN [a,b,c,d])),5)
  | 0xf3 :: 0x48 :: 0xa5 :: _ => some (.movsq,3)
  | 0x4a :: 0x8d :: 0x44 :: 0xc4 :: d :: _ => if d < 128 then some (.lea d,5) else none
  | 0x49 :: 0x89 :: 0x87 :: a :: b :: c :: d :: _ =>
    if d < 128 then some (.save (leN [a,b,c,d]),7) else none
  | 0xc3 :: _ => some (.ret,1)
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

def image (bs : Bytes) : Option Code := do
  let caller ← block 1 0x155 ((slice bs 0x155 5).map UInt8.toNat)
  let helper ← block 7 0x349 ((slice bs 0x349 37).map UInt8.toNat)
  return caller ++ helper

def fetch (bs : Bytes) (pc : Nat) := (image bs).bind (List.lookup pc)

def code : Code :=
  [(0x155,.call 0x1ef,5), (0x349,.absolute .rsi 0x400400,8),
   (0x351,.absolute .rcx 0x400408,8), (0x359,.movEdi 0x10249f00,5),
   (0x35e,.movsq,3), (0x361,.lea 24,5), (0x366,.save 0x208,7), (0x36d,.ret,1)]

variable {bs : Bytes} {pc len next dst n m : Nat} {op : Op}

theorem decoded (ok : verify bs = true) : image bs = some code := by
  obtain ⟨_,_,file⟩ := LinuxSeed.verify_iff.mp ok
  unfold image
  rw [show 0x155 = 0x100 + 0x55 by decide,show 0x349 = 0x100 + 0x249 by decide,
    ← LinuxSeed.slice_slice bs 0x100 624 _ 5 (by decide),
    ← LinuxSeed.slice_slice bs 0x100 624 _ 37 (by decide),(LinuxSeed.sections file).launcher]
  decide +kernel

theorem fetched (ok : verify bs = true) (atPC : code.lookup pc = some (op,len)) :
    fetch bs pc = some (op,len) := by rw [fetch,decoded ok]; exact atPC

/-- A repeated MOVSQ reads from the current RSI, writes to the current RDI,
advances both by the signed stride selected by DF, and decrements RCX. -/
def movsq (bs : Bytes) (env : Env) (pc fall : Nat) (x : State) : Option (Nat × State) := do
  if x.reg .rcx = 0 then return (fall,x)
  let si := x.reg .rsi
  let di := x.reg .rdi
  let v ← HostPort.Invoke.rx bs si.toNat
  let m ← (store env x.mem di.toNat 8 v).toOption
  let count := x.reg .rcx - 1
  let src := if x.df then si - 8 else si + 8
  let dst := if x.df then di - 8 else di + 8
  let y := ((x.set .rcx count).set .rsi src).set .rdi dst
  return (if count = 0 then fall else pc,{y with mem := m})

def tick (bs : Bytes) (env : Env) (pc len : Nat) (x : State) (op : Op) : Option (Nat × State) :=
  let fall := pc+len
  match op with
  | .call d => HostPort.call env pc x d
  | .absolute r addr => (HostPort.Invoke.rx bs addr).map fun v => (fall,x.set r (UInt64.ofNat v))
  | .movEdi imm => LinuxExec.tick env pc x (.movEdi imm)
  | .movsq => movsq bs env pc fall x
  | .lea disp =>
    let a := (x.reg .rsp).toNat + 8*(x.reg .r8).toNat + disp
    some (fall,x.set .rax (UInt64.ofNat a))
  | .save disp =>
    let a := ((x.reg .r15).toNat + disp)%2^64
    (store env x.mem a 8 (x.reg .rax).toNat).toOption.map fun m => (fall,{x with mem := m})
  | .ret => LinuxExec.tick env pc x .ret

inductive Steps (bs : Bytes) (env : Env) : Nat → State → Nat → State → Nat → Prop where
  | refl {pc x} : Steps bs env pc x pc x 0
  | step {pc x op len next y dst z n} : fetch bs pc = some (op,len) →
      tick bs env pc len x op = some (next,y) → Steps bs env next y dst z n →
      Steps bs env pc x dst z (n+1)

variable {env : Env} {x y z : State}

theorem one (ok : verify bs = true) (atPC : code.lookup pc = some (op,len))
    (t : tick bs env pc len x op = some (next,y)) : Steps bs env pc x next y 1 :=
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

end FormLang.Stage2.LinuxStart.Text
