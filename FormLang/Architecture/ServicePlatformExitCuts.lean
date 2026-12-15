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

/-- Every reset boundary, from entry through the pending return, reads its
instruction from current memory and continues to the same retired state. -/
theorem cut {ram x v u s m gf a t n y z B lsr pc b j} {p : ServiceRun.Pair staged B lsr}
    (d : Delivered ram x v u s m gf a) (o : Done p x v s a t n y z)
    (pre : XSteps Scrub.reset 0 (entry t) pc b j) :
    j ≤ 11283 ∧ XSteps Scrub.reset pc b 28 y (11283-j) ∧ Dispatch.Low.Stable (entry t) b ∧
    (∀ q, ¬Scrub.Low.used .a q → b.m.mem q = (entry t).m.mem q) ∧
    ∃ i, ServicePlatformInitDecode.Instruction (byte b) 0x100cb0 Scrub.reset pc i ∧
      ∀ q w, Scrub.Low.Access.attempt b i = some (q,w) → q%8=0 ∧
        ∀ delta < 8, Scrub.Low.used .a (q+delta) ∧
          X86.xlate b.m (q+delta) w = (some (q+delta),b.m.tlb,0,b.m.mem) := by
  obtain ⟨bound,tail,i,f⟩ := ServicePlatformLaunch.before_ret o.retired.path o.retired.ret pre
  obtain ⟨stable,keep,safe⟩ := Scrub.Low.Access.call o.report.call pre
  refine ⟨bound,tail,stable,keep,i,?_,(safe i f).2⟩
  refine ServicePlatformInitDecode.instruction (n := 100) ?_ (fnCode_xok Scrub.native_lowers) f
  have text : ServiceLoader.block (byte b) 0x100cb0 100 = ServiceLoader.block a.ram 0x100cb0 100 := by
    unfold ServiceLoader.block
    apply congrArg List.ofFn
    funext k
    apply ServicePlatformInitBytes.readback
    have lo : 0x100cb0 + k.val - (0x100cb0 + k.val) % 8 < 0x100d14 := by omega
    refine (keep _ ?_).trans ((o.report.ready.rest _ (.inl (Nat.lt_trans lo (by decide)))).trans
      (congrFun d.mem _))
    intro used
    exact Nat.not_le.mpr (Nat.lt_trans lo (by decide)) (Scrub.Low.Access.isolated used).2.1
  rw [text,d.reset]
  exact Scrub.reset_encoded

#print axioms cut
end FormLang.Architecture.ServicePlatformExitCuts
