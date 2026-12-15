import FormLang.Architecture.ServicePlatformExitReset
import FormLang.Architecture.ServicePlatformYieldStep
import FormLang.Backend.X64CarveLow

namespace FormLang.Architecture.ServicePlatformExitReplay
open Backend.X64

/-- Replay reset and dispatch on staged words, skipping the quota hook. -/
def run (t : BootSerialReturn.S) : Option XSt := do
  let (p, y) ← Carve.Low.run 11283 Scrub.reset 0 (ServicePlatformExitReport.entry t)
  guard (p = 28)
  let .ret ← fetchX Scrub.reset p | none
  guard (y.m.mem (y.r RSP) = 0x100521)
  guard (ServiceLifecycle.route y.m.mem (y.r 3) = some false)
  ServicePlatformYieldStep.run (ServiceDispatch.stage y)

private theorem run_steps {c p x q y n} (h : XSteps c p x q y n) :
    Carve.Low.run n c p x = some (q, y) := by
  induction h with
  | refl => rfl
  | step hf hn _ ih => simp only [Carve.Low.run, hf, hn, ih, bind, Option.bind]

theorem replay {x v m t y z irq} (r : ServicePlatformExitReset.Retired x v m t y z)
    (rd : BootExitToReset.Ready false irq (ServicePlatformExitReport.entry t)) :
    run t = some (ServicePlatformExitReset.output z) := by
  have slot : y.m.mem (y.r RSP) = 0x100521 := by
    have ra := rd.ret
    rw [rd.sp] at ra
    rw [r.effect.sp, r.effect.frame]
    · exact ra
    · exact Or.inr (Nat.le_refl _)
    · intro i hi
      simp only [Scrub.Low.stack, Scrub.Low.first, Sys.KBootPages.root]
      omega
  unfold run
  rw [run_steps r.path]
  simp only [bind, Option.bind, r.ret]
  simp [slot, r.route, guard]
  exact ServicePlatformYieldStep.replay r.branch.run r.ra r.next

#print axioms replay
end FormLang.Architecture.ServicePlatformExitReplay
