import FormLang.Architecture.ServicePlatformFirstResume

namespace FormLang.Architecture.ServicePlatformPeerSwitch
open Backend.X64 BootByteWalk ServicePlatformFirstSwitch

def selectedAt (i : Bool) (w : XSt) := switch w (Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096)

def preparedAt (i : Bool) (w : XSt) := lower (stack (selectedAt i w) 16384) 176

def selected (w : XSt) := selectedAt true w

def prepared (w : XSt) := preparedAt true w

structure Switched (w y : XSt) (i : Bool := true) : Prop where
  job : y.r 0 = BootPair.token i
  loaded : y.r 1 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
  root : y.m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096
  tlb : y.m.tlb = X86.invPcid w.m.tlb 0
  psc : y.m.psc = X86.pscInv w.m.psc 0
  sp : y.r RSP = BootInterrupt.frame i
  flags : y.cf = false ∧ y.zf = false ∧ y.df = w.df
  regs : ∀ i, i ≠ 1 → i ≠ RSP → y.r i = w.r i

theorem root_at (i : Bool) (w : XSt) :
    (selectedAt i w).m.cr3 = Sys.KBootPages.root (ServiceHandoff.jobId i) * 4096 := by cases i <;> rfl

theorem top_at (i : Bool) {w : XSt} (job : w.r 0 = BootPair.token i) :
    (stack (selectedAt i w) 16384).r RSP = BootPair.token i + 16384 := by
  exact congrArg (· + 16384) job

theorem switched_at (i : Bool) {w : XSt} (job : w.r 0 = BootPair.token i) :
    Switched w (preparedAt i w) i := by
  constructor
  case job => exact job
  case regs =>
    intro j h1 hsp
    simp only [preparedAt, lower, stack, selectedAt, switch, XSt.r, XSt.set, X86.step, X86.upd,
      ite_eq_right hsp, ite_eq_right h1]
  case sp =>
    change (stack (selectedAt i w) 16384).r RSP - 176 = _
    rw [top_at i job]
    cases i <;> rfl
  case flags =>
    simp only [preparedAt, lower, top_at i job]
    cases i <;> exact ⟨rfl, rfl, rfl⟩
  case root => exact root_at i w
  case loaded => rfl
  all_goals
    cases i <;> simp [preparedAt, lower, stack, selectedAt, switch, XSt.set, X86.step, X86.upd,
      show Sys.KBootPages.root (ServiceHandoff.jobId false) * 4096 = 0x103000 by rfl,
      show Sys.KBootPages.root (ServiceHandoff.jobId true) * 4096 = 0x10d000 by rfl]

theorem root (w : XSt) : (selected w).m.cr3 = 0x10d000 := root_at true w

theorem top {w : XSt} (job : w.r 0 = 0x113000) :
    (stack (selected w) 16384).r RSP = 0x117000 := top_at true job

theorem switched {w : XSt} (job : w.r 0 = 0x113000) : Switched w (prepared w) :=
  switched_at true job

theorem Switched.replace {w y i} (sw : Switched w y i) (m : Bytes) :
    Switched w (ServicePlatformFirstData.replace y m) i := by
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
