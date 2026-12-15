import FormLang.Architecture.ServicePilotTickRound

namespace FormLang.Architecture.ServicePilotTickContinuation
open Backend.X64 Sys.KService
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotRecurring (input)

/-- Only a completed round hands off its actual return machine. The next
call restores from that machine but starts with its own full credit. -/
theorem adjacent {ram s plan x q y n d s' plan' q' z n' d'}
    (a : ServicePilotTickRound.Step ram s plan x q y n d)
    (r : ServicePilotTickRound.Step ram s' plan' y q' z n' d') :
    ∃ next u guest out m, ∃ c : SafeCall ram s' y q' next n' u guest out m,
      ServicePilotTickRound.Path c (plan' m) z ∧ d' = (plan' m).count ∧
      ServicePilotReentry.Resumed y (input y q' s'.layout) u ∧
      (∀ t j v, j < 4 → v < 512 →
        (entryState s' y q' u).m.mem ((Sys.KBootPages.root t+j)*4096+v) =
          y.m.mem ((Sys.KBootPages.root t+j)*4096+8*v)) ∧
      (∀ p, 0x107000+8*q'.code.length ≤ p → p < 0x109000 →
        Scrub.Low.byte (entryState s' y q' u) p = 0) ∧
      (entryState s' y q' u).m.mem (BootPair.token false + 40) = 3 := by
  obtain ⟨next,u,guest,out,m,c,path,count,warm,tail⟩ := r.entry
  refine ⟨next,u,guest,out,m,c,path,count,warm a.post.2.2.1,c.tables,tail,?_⟩
  have budget := (c.every (pc := 0x200030) (k := 0) .done).timer.budget
  have keep := c.execution.run.warm.mem (BootPair.token false + 40)
    (by simp [ServicePilotDenied.TableByte, Sys.KBootPages.root, BootPair.token]) (by decide)
  exact keep.symm.trans budget

#print axioms adjacent
end FormLang.Architecture.ServicePilotTickContinuation
