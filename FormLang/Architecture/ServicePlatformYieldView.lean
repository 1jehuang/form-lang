import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldView
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

/-- Live inputs to the register save at the common interrupt label. -/
structure Input (o : Output) (e : Event) : Prop where
  pc : e.trap.rip = 0x100239
  sp : 8*e.trap.rsp = 0x10cfc8
  root : o.cpu.m.cr3 = 0x103000
  current : word e.ram 0x101128 = 0x109000
  vec : word e.ram 0x10cfc8 = 128
  error : word e.ram 0x10cfd0 = 0
  ip : word e.ram 0x10cfd8 = 0x200002
  cs : word e.ram 0x10cfe0 = 0x23
  flags : word e.ram 0x10cfe8 = 0x202
  rsp : word e.ram 0x10cff0 = 0x205000
  ss : word e.ram 0x10cff8 = 0x1b
  fits : ∀ i ∈ BootInterrupt.regs, e.trap.gpr i < 2^64
  cpl : Sys.X86Trap.cpl e.trap = 0

variable {B : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {ram b : Bytes} {x : XSt}
  {scratch : Sys.X86Trap.St} {t : Sys.KBootPages.Tenant} {o : Output} {e : Event}

theorem input (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) : Input o e := by
  have read (a : Nat) (h : a%8 = 0) : word e.ram a =
      (ServicePlatformIntDelivery.model o gf (ServicePlatformFirst.afterFetch o.ram)).m.mem a :=
    d.normal.aligned a h
  have base : BootInterrupt.frame false = 0x10cf50 := by decide
  refine ⟨d.normal.pc,d.normal.stack,ret.switched.root,?_,?_,?_,?_,?_,?_,?_,?_,?fits,d.normal.kernel⟩
  case fits =>
    intro i hi
    have ne : i ≠ RSP := fun eq => (show RSP ∉ BootInterrupt.regs by decide) (eq ▸ hi)
    have reg := congrFun d.normal.regs i
    change X86.upd e.trap.gpr RSP (8*e.trap.rsp) i =
      X86.upd o.user.gpr RSP (BootInterrupt.frame false + 120) i at reg
    simp only [X86.upd, ite_eq_right ne] at reg
    rw [reg,ret.first.regs i hi]
    split <;> decide
  all_goals
    rw [read _ (by decide)]
    simp [ServicePlatformIntDelivery.model, BootInterrupt.install, base, BootInterrupt.current,
      show BootPair.token false = 0x109000 by decide, BootGate.trap, BootGate.vector, ServiceStart.afterInt,
      ret.first.pc, ret.first.flags, ret.first.sp, ret.first.ss]

#print axioms input
end FormLang.Architecture.ServicePlatformYieldView
