import FormLang.Architecture.ServicePlatformInt

namespace FormLang.Architecture.ServicePlatformYieldView
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformFirstResume (Output)
open ServicePlatformIntRun (Event)

/-- Live inputs to the register save at the common interrupt label. -/
structure Input (o : Output) (e : Event) (i : Bool := false) : Prop where
  pc : e.trap.rip = 0x100239
  sp : 8*e.trap.rsp = BootInterrupt.frame i + 120
  root : o.cpu.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
  current : word e.ram 0x101128 = BootPair.token i
  vec : word e.ram (BootInterrupt.frame i + 120) = 128
  error : word e.ram (BootInterrupt.frame i + 128) = 0
  ip : word e.ram (BootInterrupt.frame i + 136) = 0x200002
  cs : word e.ram (BootInterrupt.frame i + 144) = 0x23
  flags : word e.ram (BootInterrupt.frame i + 152) = 0x202
  rsp : word e.ram (BootInterrupt.frame i + 160) = 0x205000
  ss : word e.ram (BootInterrupt.frame i + 168) = 0x1b
  fits : ∀ i ∈ BootInterrupt.regs, e.trap.gpr i < 2^64
  cpl : Sys.X86Trap.cpl e.trap = 0

variable {B : Nat} {lsr gf : Nat → Nat} {retire : BootInterrupt.Hook}
  {p : ServiceRun.Pair staged B lsr} {ram b : Bytes} {x : XSt}
  {scratch : Sys.X86Trap.St} {t : Sys.KBootPages.Tenant} {o : Output} {e : Event}

theorem input_at (i : Bool) {o : Output} {e : Event} {gf : Nat → Nat} {m : Bytes}
    (first : ServiceStart.Initial i o.user)
    (root : o.cpu.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)
    (normal : ServicePlatformIntDelivery.Normal o gf m e i) : Input o e i := by
  have read (a : Nat) (h : a%8 = 0) : word e.ram a =
      (ServicePlatformIntDelivery.model o gf m i).m.mem a :=
    normal.aligned a h
  refine ⟨normal.pc,normal.stack,root,?_,?_,?_,?_,?_,?_,?_,?_,?fits,normal.kernel⟩
  case fits =>
    intro r hi
    have ne : r ≠ RSP := fun eq => (show RSP ∉ BootInterrupt.regs by decide) (eq ▸ hi)
    have reg := congrFun normal.regs r
    change X86.upd e.trap.gpr RSP (8*e.trap.rsp) r =
      X86.upd o.user.gpr RSP (BootInterrupt.frame i + 120) r at reg
    simp only [X86.upd, ite_eq_right ne] at reg
    rw [reg,first.regs r hi]
    split <;> cases i <;> decide
  all_goals
    cases i <;> rw [read _ (by decide)]
    all_goals simp [ServicePlatformIntDelivery.model, BootInterrupt.install, BootInterrupt.current,
      show BootInterrupt.frame false = 0x10cf50 by decide,
      show BootInterrupt.frame true = 0x116f50 by decide,
      BootGate.trap, BootGate.vector, ServiceStart.afterInt,
      first.pc, first.flags, first.sp, first.ss]

theorem input (ret : ServicePlatformFirstEntry.Returned t x b scratch o)
    (d : ServicePlatformInt.Delivered ram x scratch gf retire p o e) : Input o e :=
  input_at false ret.first ret.switched.root d.normal

#print axioms input_at
#print axioms input
end FormLang.Architecture.ServicePlatformYieldView
