import FormLang.Architecture.ServicePlatformFirstResume

namespace FormLang.Architecture.ServicePlatformPeerSwitch
open Backend.X64 BootByteWalk ServicePlatformFirstSwitch

def selected (w : XSt) := switch w 0x10d000

def prepared (w : XSt) := lower (stack (selected w) 16384) 176

structure Switched (w y : XSt) : Prop where
  job : y.r 0 = 0x113000
  loaded : y.r 1 = 0x10d000
  root : y.m.cr3 = 0x10d000
  tlb : y.m.tlb = X86.invPcid w.m.tlb 0
  psc : y.m.psc = X86.pscInv w.m.psc 0
  sp : y.r RSP = BootInterrupt.frame true
  flags : y.cf = false ∧ y.zf = false ∧ y.df = w.df
  regs : ∀ i, i ≠ 1 → i ≠ RSP → y.r i = w.r i

theorem root (w : XSt) : (selected w).m.cr3 = 0x10d000 := by rfl

theorem top {w : XSt} (job : w.r 0 = 0x113000) :
    (stack (selected w) 16384).r RSP = 0x117000 := by
  unfold XSt.r at job
  simp [stack, selected, switch, XSt.r, XSt.set, X86.step, X86.upd, RSP, job]

theorem switched {w : XSt} (job : w.r 0 = 0x113000) : Switched w (prepared w) := by
  constructor
  case regs =>
    intro i h1 hsp
    simp only [prepared, lower, stack, selected, switch, XSt.r, XSt.set, X86.step, X86.upd,
      ite_eq_right hsp, ite_eq_right h1]
  case sp =>
    rw [show BootInterrupt.frame true = 0x116f50 by rfl]
    unfold XSt.r at job
    simp [prepared, lower, stack, selected, switch, XSt.r, XSt.set, X86.step, X86.upd, RSP, job]
  all_goals
    unfold XSt.r at job
    simp [prepared, lower, stack, selected, switch, XSt.r, XSt.set, X86.step, X86.upd, RSP, job]

theorem Switched.replace {w y} (sw : Switched w y) (m : Bytes) :
    Switched w (ServicePlatformFirstData.replace y m) := by
  constructor <;> simp only [ServicePlatformFirstData.replace, XSt.r]
  · exact sw.job
  · exact sw.loaded
  · exact sw.root
  · exact sw.tlb
  · exact sw.psc
  · exact sw.sp
  · exact sw.flags
  · exact sw.regs

end FormLang.Architecture.ServicePlatformPeerSwitch
