import FormLang.Architecture.BootGate
import FormLang.Architecture.ServicePlatformIntFrame

namespace FormLang.Architecture.ServicePlatformNormalizePush
open BootByteWalk (Bytes)
open Sys.X86Trap (St deliver)

/-- Advance past one PUSH and update both stack representations. -/
def push (v len : Nat) (x : St) (m : Bytes) : St × Bytes :=
  ({BootGate.push v x with rip := x.rip + len}, ServicePlatformFirstWrites.put m (8*(x.rsp-1)) v)

theorem off (v len : Nat) (x : St) (m : Bytes) (a : Nat)
    (lo : a < 8*(x.rsp-1) ∨ 8*(x.rsp-1)+8 ≤ a) : (push v len x m).2 a = m a :=
  ServicePlatformFirstWrites.off m _ v a lo

theorem pair (pc : Nat) (gf : Nat → Nat) (u : St) (m : Bytes) (v : Nat) :
    let hw := deliver pc gf u
    let a := push 0 2 hw m
    push v 5 a.1 a.2 = ({BootGate.push v (BootGate.push 0 hw) with rip := pc+7},
      ServicePlatformIntFrame.stub m (8*u.rsp0) v) := by
  refine Prod.ext rfl ?_
  change ServicePlatformFirstWrites.put (ServicePlatformFirstWrites.put m (8*(u.rsp0-5-1)) 0)
    (8*(u.rsp0-5-1-1)) v = ServicePlatformIntFrame.stub m (8*u.rsp0) v
  rw [show 8*(u.rsp0-5-1) = 8*u.rsp0-48 by omega,
      show 8*(u.rsp0-5-1-1) = 8*u.rsp0-56 by omega]
  rfl

end FormLang.Architecture.ServicePlatformNormalizePush
