import FormLang.Stage2.HostPortResetMachine
import FormLang.Stage2.HostPortResetEndpoint
import FormLang.Stage2.LinuxPackMachine

/-!
# Command 5/6 execution on the caller's byte machine

Use `LinuxPack.image` for the dispatch, guards and loops. Reuse the
`CheckedIO` instructions shared with the logger. The additional forms
below have the same sequential long-mode projection (Intel SDM
253665-086US, Vol. 2): wrapping GPRs, CF, ZF, DF, immutable image,
no asynchronous events, MMIO or timing. Each REP MOVSQ iteration is
one step. A failed translation has no successor. RET is a boundary here,
executed separately by `CheckedIO.Endpoint` using the actual stack.
-/
namespace FormLang.Stage2.HostPort.Pack
open Artifact (Bytes)
open LinuxExec (State)
open Hardware MemoryAccess
open LinuxPack (Op)
open CheckedIO (advance)

def tick (env : Env) (pc len : Nat) (x : State) : Op → Option (Nat × State)
  | .test 1 => some (pc+len,x.setFlags false (x.reg .rcx == 0))
  | .movzxByte => do
    let v ← (load env x.mem (x.reg .rsi).toNat 1).toOption
    return (pc+len,x.set .rax (UInt64.ofNat v))
  | .incRSI =>
    let s := x.reg .rsi + 1
    some (pc+len,(x.set .rsi s).setFlags x.cf (s == 0))
  | .lods k => do
    let v ← (load env x.mem (x.reg .rsi).toNat k).toOption
    return (pc+len,(x.set .rax (UInt64.ofNat v)).set .rsi (advance x .rsi (UInt64.ofNat k)))
  | .stos k => do
    let m ← (MemoryAccess.store env x.mem (x.reg .rdi).toNat k (x.reg .rax).toNat).toOption
    return (pc+len,{x.set .rdi (advance x .rdi (UInt64.ofNat k)) with mem := m})
  | .shrRAX32 =>
    let a := (x.reg .rax).toNat
    let hi := a / 2^32
    some (pc+len,(x.set .rax (UInt64.ofNat hi)).setFlags (a / 2^31 % 2 = 1) (hi = 0))
  | .repMovsq => do
    if x.reg .rcx == 0 then return (pc+len,x)
    let v ← (load env x.mem (x.reg .rsi).toNat 8).toOption
    let m ← (MemoryAccess.store env x.mem (x.reg .rdi).toNat 8 v).toOption
    let y := (x.set .rsi (advance x .rsi 8)).set .rdi (advance x .rdi 8)
    let n := x.reg .rcx - 1
    return (if n == 0 then pc+len else pc,{y.set .rcx n with mem := m})
  | op => CheckedIO.tick env (pc+len) x (.basic op)

inductive Steps (bs : Bytes) (env : Env) : Nat → State → Nat → State → Prop where
  | refl {pc x} : Steps bs env pc x pc x
  | step {pc x op len next y exit z} : LinuxPack.fetch (LinuxPack.image bs) pc = some (op,len) →
      tick env pc len x op = some (next,y) → Steps bs env next y exit z → Steps bs env pc x exit z

/-- The service interval starts *after* the CALL and stops *before* RET.
No external operation or unobserved memory patch occurs in `body`. -/
structure Run (bs : Bytes) (w : Window) (ev : Event) (ip : Nat) (x : State)
    (exit : Nat) (y : State) : Prop where
  request : Request bs w ev ip x
  body : Steps bs w.env 0x180 x exit y
  endpoint : CheckedIO.Endpoint bs w ev ip x exit y

end FormLang.Stage2.HostPort.Pack
