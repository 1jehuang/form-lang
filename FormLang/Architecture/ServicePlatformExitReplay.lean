import FormLang.Architecture.ServicePlatformExitReset
import FormLang.Architecture.ServicePlatformReset
import FormLang.Architecture.ServicePlatformYieldStep
import FormLang.Backend.X64CarveLow

namespace FormLang.Architecture.ServicePlatformExitReplay
open Backend.X64
open BootCallSite (service)
open ServicePlatformExitReport (entry)

/-- Replay reset and dispatch on staged words, skipping the quota hook. -/
def body (i : Bool) (u : XSt) : Option XSt := do
  let (p, y) ← Carve.Low.run 11283 Scrub.reset 0 u
  guard (p = 28)
  let .ret ← fetchX Scrub.reset p | none
  guard (y.m.mem (y.r RSP) = 0x100521)
  guard (ServiceLifecycle.route y.m.mem (y.r 3) = some i)
  ServicePlatformYieldStep.runTo (if i then 21 else 22)
    (if i then service.donePC else service.resumePC) (ServiceDispatch.stage y)

def runAt (i : Bool) (t : BootSerialReturn.S) := body i (entry t)

/-- Start at the PC and registers left by the row, not a constructed call. -/
def linked (i : Bool) (m : BootByteWalk.Bytes) (t : BootSerialReturn.S) : Option XSt := do
  let u ← ServicePlatformResetStep.enter m t
  body i u

theorem linked_eq {m t} (i : Bool)
    (path : ServicePlatformResetStep.Path m t (ServicePlatformReset.target t) 15) :
    linked i m t = runAt i t := by
  have e : ServicePlatformResetStep.enter m t = some (entry t) :=
    ServicePlatformResetStep.entered path rfl
  simp only [linked, e, Option.bind_eq_bind, Option.bind_some, runAt]

def run (t : BootSerialReturn.S) : Option XSt := runAt false t

private theorem run_steps {c p x q y n} (h : XSteps c p x q y n) :
    Carve.Low.run n c p x = some (q, y) := by
  induction h with
  | refl => rfl
  | step hf hn _ ih => simp only [Carve.Low.run, hf, hn, ih, bind, Option.bind]

theorem replay_at (i : Bool) {irq t y z} (rd : BootExitToReset.Ready i irq (entry t))
    (path : XSteps Scrub.reset 0 (entry t) 28 y 11283) (ret : fetchX Scrub.reset 28 = some .ret)
    (eff : Scrub.Low.Result (ServiceHandoff.jobId i) (entry t) y)
    (route : ServiceLifecycle.route y.m.mem (y.r 3) = some i)
    (br : ServiceDispatch.Branch i y z (if i then 21 else 22))
    (ra : z.m.mem (z.r RSP) = 0x100326)
    (pc : BootCallSite.nextPC service z = if i then service.donePC else service.resumePC) :
    runAt i t = some (ServicePlatformExitReset.output z) := by
  have slot : y.m.mem (y.r RSP) = 0x100521 := by
    have ra := rd.ret
    rw [rd.sp] at ra
    rw [eff.sp, eff.frame]
    · exact ra
    · exact Or.inr (Nat.le_refl _)
    · intro j hj
      simp only [Scrub.Low.stack, Scrub.Low.first, Sys.KBootPages.root]
      omega
  unfold runAt body
  rw [run_steps path]
  simp only [bind, Option.bind, ret]
  simp [slot, route, guard]
  exact ServicePlatformYieldStep.replayTo br.run ra pc

theorem replay {x v m t y z irq} (r : ServicePlatformExitReset.Retired x v m t y z)
    (rd : BootExitToReset.Ready false irq (ServicePlatformExitReport.entry t)) :
    run t = some (ServicePlatformExitReset.output z) := by
  exact replay_at false rd r.path r.ret r.effect r.route r.branch r.ra r.next

#print axioms linked_eq
#print axioms replay_at
#print axioms replay
end FormLang.Architecture.ServicePlatformExitReplay
