import FormLang.Architecture.ServicePlatformVoluntaryFrame
import FormLang.Architecture.ServicePlatformVoluntaryTrace
import FormLang.Architecture.ServicePlatformVoluntaryInput
import FormLang.Architecture.ServicePlatformVoluntaryStep
import FormLang.Architecture.ServicePlatformVoluntaryClassify
import FormLang.Architecture.ServicePlatformYieldCall

namespace FormLang.Architecture.ServicePlatformVoluntaryRegs
open Backend.X64

def after (x : XSt) := exec1 .ret (ServicePlatformVoluntaryTrace.ready x)

def exit (x : XSt) := ServicePlatformFrontSave.flags
  (ServicePlatformVoluntaryStep.kept (ServicePlatformVoluntaryClassify.args (after x))) false false

open BootPair (token)
open BootInterrupt (frame)
open ServicePlatformVoluntaryInput (cpu)
open X86 (upd)

private theorem updates (a : XSt) (r : Nat → Nat) (root : Nat) (i : Bool)
    (sp : a.r RSP = frame i) (cr : a.r 0 = root) (job : a.r 3 = token i)
    (peer : a.m.mem (token i + 16) = token (!i))
    (rest : ∀ j, j ≠ RSP → j ≠ 0 → j ≠ 3 → a.r j = r j) :
    (ServicePlatformVoluntaryStep.kept (ServicePlatformVoluntaryClassify.args a)).m.reg =
      upd (upd (upd (upd (upd (upd r RSP (frame i)) 3 (token i)) 0 root)
        7 (token i)) 6 (token (!i))) 2 (token i) := by
  have base : a.m.reg = upd (upd (upd r RSP (frame i)) 3 (token i)) 0 root := by
    funext j
    by_cases h : j = 0
    · subst j; exact cr
    by_cases k : j = 3
    · subst j; exact job
    by_cases l : j = RSP
    · subst j; exact sp
    simpa [upd, h, k, l, XSt.r] using rest j l h k
  change upd (upd (upd (upd a.m.reg 7 (a.r 3)) 6 (a.m.mem (a.r 3 + 16))) 2 0) 2 (a.r 3) = _
  rw [job, peer, base]
  funext j
  by_cases h : j = 2 <;> simp [upd, h]

private theorem transfer {x i} (h : BootInterrupt.Incoming x i)
    (other : x.m.mem (token i + 16) = token (!i)) :
    (exit x).m.reg = upd (upd (upd (upd (upd (upd x.m.reg RSP (frame i)) 3 (token i))
      0 x.m.cr3) 7 (token i)) 6 (token (!i))) 2 (token i) ∧ (exit x).df = false := by
  obtain ⟨_,sp,mem,df,r⟩ := ServicePlatformVoluntaryTrace.ret h
  obtain ⟨_,cr,job,d,rest⟩ := ServicePlatformVoluntaryFrame.regs h
  have outside : token i + 16 < BootWrapped.stack i ∨ frame i + 120 ≤ token i + 16 := by
    cases i <;> decide
  have peer := (ServicePlatformVoluntaryFrame.saved h).2.2 _ outside
  unfold exit after
  generalize exec1 .ret (ServicePlatformVoluntaryTrace.ready x) = a at sp mem df r ⊢
  unfold ServicePlatformVoluntaryTrace.ready at df mem r
  generalize ServicePlatformFrontFields.cpu x = b at df mem r cr job d rest peer
  refine ⟨?_, df.trans d⟩
  exact updates a x.m.reg x.m.cr3 i sp
    ((r 0 (by decide)).trans cr) ((r 3 (by decide)).trans job)
    ((congrFun mem _).trans (peer.trans other))
    (fun j l h k => (r j l).trans (rest j l h k))

theorem regs {o e i} (s : ServicePlatformYieldState.State o e i) :
    let y := exit (cpu i o e)
    let z := ServicePlatformYieldCall.argsAt i o e
    y.m.reg = z.m.reg ∧ y.df = z.df ∧ y.cf = z.cf ∧ y.zf = z.zf := by
  have t := transfer (ServicePlatformVoluntaryInput.incoming s) s.other
  refine ⟨?_, t.2, rfl, rfl⟩
  rw [t.1, (ServicePlatformVoluntaryInput.fields s).2.2.2.2]
  rfl

#print axioms regs
end FormLang.Architecture.ServicePlatformVoluntaryRegs
