import FormLang.Architecture.ServicePlatformVoluntaryFrame
import FormLang.Architecture.ServicePlatformVoluntaryInput
import FormLang.Architecture.ServicePlatformYieldTrace
import FormLang.Architecture.ServicePlatformInitBytes

namespace FormLang.Architecture.ServicePlatformVoluntaryBytes
open BootInterrupt (frame regs)
open BootWrapped (stack)
open ServicePlatformVoluntaryInput (cpu incoming)
open ServicePlatformYieldTrace (stackAt outside_at registers_at)

private theorem projected (i : Bool) (x : Backend.X64.XSt) (m : BootByteWalk.Bytes) :
    (ServicePlatformYieldCache.projectAt i (ServicePlatformFirstData.replace x m)).r = x.r := by
  funext j
  simp only [Backend.X64.XSt.r, ServicePlatformYieldCache.projectAt, ServicePlatformFirstData.replace]

theorem aligned {o e i} (s : ServicePlatformYieldState.State o e i) (a : Nat) (al : a%8=0) :
    (ServicePlatformFrontFields.cpu (cpu i o e)).m.mem a =
      BootByteWalk.word (stackAt i e 0x100295) a := by
  obtain ⟨pc, saved, outside⟩ := ServicePlatformVoluntaryFrame.saved (incoming s)
  have base : frame i = stack i + 8 := rfl
  have sa : stack i % 8 = 0 := by cases i <;> decide
  by_cases sep : a+8 ≤ stack i ∨ frame i + 120 ≤ a
  · rw [outside_at i e _ a sep]
    exact outside a (by omega)
  by_cases ret : a = stack i
  · subst a
    rw [pc, stackAt, ServicePlatformFirstWrites.readback]
  let k := (frame i + 120 - a) / 8 - 1
  have len : regs.length = 15 := rfl
  have hk : k < regs.length := by unfold k; omega
  have addr : a = frame i + 120 - 8*(k+1) := by unfold k; omega
  rw [addr, registers_at s.input _ k hk]
  exact (saved k hk).trans (congrFun (projected i (e.kernel o.cpu) e.ram) regs[k])

theorem bytes {o e i} (s : ServicePlatformYieldState.State o e i) :
    ServicePlatformInitBytes.byte (ServicePlatformFrontFields.cpu (cpu i o e)) =
      stackAt i e 0x100295 := by
  funext v
  exact ServicePlatformInitBytes.readback _ _ v (aligned s _ (by omega))

#print axioms aligned
#print axioms bytes
end FormLang.Architecture.ServicePlatformVoluntaryBytes
