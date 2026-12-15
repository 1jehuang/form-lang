import FormLang.Architecture.ServicePlatformExitTail
import FormLang.Architecture.ServicePlatformInitDecode
import FormLang.Architecture.ServicePlatformLaunch
import FormLang.Backend.X64ResetAccess

namespace FormLang.Architecture.ServicePlatformExitCuts
open Backend.X64 Backend.X64ShippedAccept BootByteWalk
open ServicePlatformExitTail (Done)
open ServicePlatformExitGate (Delivered)
open ServicePlatformExitReport (entry)
open ServicePlatformInitBytes (byte)

structure Input (i : Bool) (m : Bytes) (irq u y : XSt) : Prop where
  mem : irq.m.mem = word m
  reset : ServiceLoader.block m 0x100cb0 100 = Scrub.resetBytes
  incoming : BootInterrupt.Incoming irq i
  ready : BootExitToReset.Ready i irq u
  call : Scrub.Low.Call (ServiceHandoff.jobId i) u
  path : XSteps Scrub.reset 0 u 28 y 11283
  ret : fetchX Scrub.reset 28 = some .ret
  effect : Scrub.Low.Result (ServiceHandoff.jobId i) u y

theorem inputA {ram x v u s m gf a t n y z B lsr} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z) :
    Input false a.ram (ServicePlatformExitGate.handler s a) (entry t) y :=
  ⟨d.mem,d.reset,d.sample.incoming,o.report.ready,o.report.call,o.retired.path,
    o.retired.ret,o.retired.effect⟩

/-- Every reset boundary, from entry through the pending return, reads its
instruction from current memory and continues to the same retired state. -/
theorem cut_at {i m irq u y pc b j} (h : Input i m irq u y)
    (pre : XSteps Scrub.reset 0 u pc b j) :
    j ≤ 11283 ∧ XSteps Scrub.reset pc b 28 y (11283-j) ∧ Dispatch.Low.Stable u b ∧
    (∀ q, ¬Scrub.Low.used (ServiceHandoff.jobId i) q → b.m.mem q = u.m.mem q) ∧
    ∃ ins, ServicePlatformInitDecode.Instruction (byte b) 0x100cb0 Scrub.reset pc ins ∧
      ∀ q w, Scrub.Low.Access.attempt b ins = some (q,w) → q%8=0 ∧
        ∀ delta < 8, Scrub.Low.used (ServiceHandoff.jobId i) (q+delta) ∧
          X86.xlate b.m (q+delta) w = (some (q+delta),b.m.tlb,0,b.m.mem) := by
  obtain ⟨bound,tail,ins,f⟩ := ServicePlatformLaunch.before_ret h.path h.ret pre
  obtain ⟨stable,keep,safe⟩ := Scrub.Low.Access.call h.call pre
  refine ⟨bound,tail,stable,keep,ins,?_,(safe ins f).2⟩
  refine ServicePlatformInitDecode.instruction (n := 100) ?_ (fnCode_xok Scrub.native_lowers) f
  have text : ServiceLoader.block (byte b) 0x100cb0 100 = ServiceLoader.block m 0x100cb0 100 := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext k
    apply ServicePlatformInitBytes.readback
    have lo : 0x100cb0 + k.val - (0x100cb0 + k.val) % 8 < 0x100d14 := by omega
    refine (keep _ ?_).trans ((h.ready.rest _ (.inl (Nat.lt_trans lo (by cases i <;> decide)))).trans
      (congrFun h.mem _))
    intro used
    exact Nat.not_le.mpr (Nat.lt_trans lo (by cases i <;> decide)) (Scrub.Low.Access.isolated used).2.1
  rw [text,h.reset]
  exact Scrub.reset_encoded

theorem cut {ram x v u s m gf a t n y z B lsr pc b j} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z)
    (pre : XSteps Scrub.reset 0 (entry t) pc b j) :
    j ≤ 11283 ∧ XSteps Scrub.reset pc b 28 y (11283-j) ∧ Dispatch.Low.Stable (entry t) b ∧
    (∀ q, ¬Scrub.Low.used .a q → b.m.mem q = (entry t).m.mem q) ∧
    ∃ i, ServicePlatformInitDecode.Instruction (byte b) 0x100cb0 Scrub.reset pc i ∧
      ∀ q w, Scrub.Low.Access.attempt b i = some (q,w) → q%8=0 ∧
        ∀ delta < 8, Scrub.Low.used .a (q+delta) ∧
          X86.xlate b.m (q+delta) w = (some (q+delta),b.m.tlb,0,b.m.mem) :=
  by
    have result := cut_at (inputA d o) pre
    rw [show ServiceHandoff.jobId false = .a from rfl] at result
    exact result

#print axioms cut_at
#print axioms cut
end FormLang.Architecture.ServicePlatformExitCuts
