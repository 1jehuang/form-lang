import FormLang.Architecture.ServicePlatformVoluntaryRun
import FormLang.Architecture.ServicePlatformVoluntaryRange
import FormLang.Architecture.ServicePlatformVoluntaryRegs
import FormLang.Architecture.ServicePlatformVoluntaryValid
import FormLang.Architecture.ServicePlatformVoluntaryOperands

/-! Both synchronous yields enter from their own interrupt snapshots. Every
PC through the pre-dispatch TEST/JNE is computed by the extended runner. -/
namespace FormLang.Architecture.ServicePlatformVoluntaryPath
open Backend.X64 BootByteWalk
open BootSerialReturn (S)
open ServicePlatformFrontStep (start)
open ServicePlatformVoluntaryInput (cpu incoming)
open ServicePlatformVoluntaryTrace (ready)
open ServicePlatformVoluntaryRun (run step prior)
open ServicePlatformVoluntaryRegs (exit after)
open ServicePlatformVoluntaryClassify (args)
open ServicePlatformVoluntaryStep (kept)
open ServicePlatformYieldState (State)
open ServicePlatformInitBytes (byte)

/-- Keep the count equality separate from the interpreter: reducing a closed
fuel under a symbolic state would unfold the whole prefix. -/
theorem join {lsr m s t u n k} (p : run lsr m n s = some t) (q : run lsr m k t = some u)
    (j : Nat) (len : n+k = j) : run lsr m j s = some u := by
  subst j
  exact ServicePlatformVoluntaryRun.trans p q

theorem checks {m s t n} (lsr : Nat → Nat) (p : ServicePlatformVoluntaryStep.Path m s t n) :
    run lsr m n s = some t := by
  apply ServicePlatformHandlerRun.lift p
  intro v op len f
  have pc := ServicePlatformVoluntaryStep.range f
  rw [step, ServicePlatformVoluntaryRange.free f, ite_eq_right (by omega),
    ServicePlatformHandlerStep.decode, f]
  rfl

theorem returned {x i m} (lsr : Nat → Nat) (txt : ServicePlatformYieldText.Text m)
    (h : BootInterrupt.Incoming x i) (v : x.m.mem (x.r RSP) = 128) :
    run lsr m 31 (start x) = some ⟨after x,0x100295,0,[]⟩ := by
  have front := prior (ServicePlatformHandlerPart.front lsr
    (ServicePlatformFront.path txt h (.inr v)))
  have trace := prior (ServicePlatformHandlerPart.guardPC lsr
    (ServicePlatformVoluntaryTrace.vector txt h v))
  have pop := ServicePlatformVoluntaryRun.ret lsr txt (ServicePlatformVoluntaryTrace.ret h).1
  have pair := ServicePlatformVoluntaryRun.trans front trace
  have done := join pair pop 31 rfl
  unfold after
  exact done

private theorem validate {x : XSt} {m} (lsr : Nat → Nat) (txt : ServicePlatformYieldText.Text m)
    (ss : x.m.mem (x.r RSP+168) = 0x1b) (sp : x.m.mem (x.r RSP+160) = 0x205000)
    (ip : x.m.mem (x.r RSP+136) = 0x200002) (nz : x.r 3 % 2^64 ≠ 0) :
    run lsr m 13 ⟨x,0x1002b7,0,[]⟩ = some ⟨ServicePlatformFrontSave.flags (kept x) false false,0x100310,0,[]⟩ := by
  have ok := ServicePlatformVoluntaryValid.validate txt ss (by rw [sp]; decide)
    (by rw [sp]; decide) (by rw [ip]; decide) (by rw [ip]; decide)
  have branch := ServicePlatformVoluntaryClassify.keep (x := kept x) txt nz
  have scan := checks lsr ok
  have jump := prior (ServicePlatformHandlerPart.setup lsr branch)
  have done := join scan jump 13 rfl
  exact done

private theorem suffix {a : XSt} {m} (lsr : Nat → Nat) (txt : ServicePlatformYieldText.Text m)
    (v : a.m.mem (a.r RSP+120) = 128)
    (ss : a.m.mem (a.r RSP+168) = 0x1b) (sp : a.m.mem (a.r RSP+160) = 0x205000)
    (ip : a.m.mem (a.r RSP+136) = 0x200002) (nz : a.r 3 % 2^64 ≠ 0) :
    run lsr m 18 ⟨a,0x100295,0,[]⟩ = some ⟨ServicePlatformFrontSave.flags (kept (args a)) false false,0x100310,0,[]⟩ := by
  have test := prior (ServicePlatformHandlerPart.setup lsr (ServicePlatformVoluntaryClassify.classify txt v))
  have accept := validate (x := args a) lsr txt ss sp ip nz
  have done := join test accept 18 rfl
  exact done

theorem path {o e i} (s : State o e i) (lsr : Nat → Nat) :
    run lsr e.ram 49 (start (cpu i o e)) = some ⟨exit (cpu i o e),0x100310,0,[]⟩ := by
  have txt := s.live.text
  have ret := returned lsr txt (incoming s) (ServicePlatformVoluntaryInput.fields s).1
  obtain ⟨v,ss,sp,ip,job,_⟩ := ServicePlatformVoluntaryOperands.fields s
  have nz : (exec1 .ret (ready (cpu i o e))).r 3 % 2^64 ≠ 0 := by rw [job]; cases i <;> decide
  have rest := suffix (a := exec1 .ret (ready (cpu i o e))) lsr txt v ss sp ip nz
  unfold after at ret
  have done := join ret rest 49 rfl
  unfold exit after
  exact done

#print axioms join
#print axioms checks
#print axioms returned
#print axioms path
end FormLang.Architecture.ServicePlatformVoluntaryPath
