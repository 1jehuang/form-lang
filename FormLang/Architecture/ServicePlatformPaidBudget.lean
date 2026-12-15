import FormLang.Architecture.ServicePlatformSerialBudget
import FormLang.Architecture.ServicePlatformFinalClock

namespace FormLang.Architecture.ServicePlatformPaidBudget
open Backend.X64 Backend.X64ShippedAccept Backend.X64StagedRun Backend.X64StagedPolicy
open ServicePlatformConsole ServicePlatformQueue

/-- Price the paired logs and the observed DONE suffix on one readiness stream. -/
theorem actual {B lsr j} (p : ServiceRun.Pair staged B lsr) (w : BootSerialReturn.Within B lsr)
    (io : ServicePlatformConsole.Console p j) :
    ServicePlatformSerialBudget.Costs lsr j p.a.m p.d.m (ServicePlatformDone.fuel p j) := by
  have a := lane_cursor admission w p.a
  have d := rows_cursor admission w p
  have done := io.observed
  rw [correspondence admission staged_exit w, stream, ServicePlatformQueue.append, d,
    Option.bind_some] at done
  rw [rows, ServicePlatformQueue.append, a, Option.bind_some] at d
  rw [ServicePortLog.lane admission staged_exit, show ServiceHandoff.jobId false = .a from rfl,
    staged_answers.1] at a
  rw [ServicePortLog.lane admission staged_exit, show ServiceHandoff.jobId true = .b from rfl,
    staged_answers.2] at d
  obtain ⟨first, second⟩ := ServicePlatformFinalClock.price p
  refine ⟨B, p.a.t.reads, p.a.t.reads + p.d.t.reads, a, d, ?_, first, ?_, rfl⟩
  · cases h : cursor lsr B (p.a.t.reads + p.d.t.reads) (Receipt.banner true) <;>
      rw [h] at done
    · contradiction
    · exact congrArg some (congrArg (fun t => t.2.2) (Option.some.inj done))
  · rw [Nat.add_sub_cancel_left, second]

#print axioms actual
end FormLang.Architecture.ServicePlatformPaidBudget
