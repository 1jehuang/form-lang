import FormLang.Architecture.ServicePlatformPaid
import FormLang.Architecture.ServicePlatformSerialReads

/-! Projected port counts for the two settled dispatches followed by DONE. -/
namespace FormLang.Architecture.ServicePlatformPaidLog
open BootSerialReturn (S Uart)
open ServicePortLog (writes)
open Backend.X64StagedRun (wire)
open ServicePlatformSerialReads

variable {ram x scratch gf retire B lsr j s last t regs n l r u}
  {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}

theorem shape (d : ServicePlatformPaid.Complete ram x scratch gf retire p j s last t regs n l r u) :
    ∃ v : S, Uart v ∧ u.log = v.log ++ [.wr 0xf4 16] ∧ writes v.log = wire ∧
      polls v.log = j ∧ v.log.length = j + 119 := by
  apply shapeOfCounted _ d.report
  cases d.chain with
  | link _ _ _ _ one _ _ _ _ two _ _ first second _ =>
    apply countedStart
    · rw [first]
      have h := row one.settled.trace.route.run rfl
      exact h
    · rw [second]
      have h := row two.settled.trace.route.run rfl
      exact h

theorem total (d : ServicePlatformPaid.Complete ram x scratch gf retire p j s last t regs n l r u) :
    polls u.log = j ∧ u.log.length = j + 120 := by
  obtain ⟨v,_,log,_,rd,len⟩ := shape d
  rw [log,polls_append,rd,List.length_append,len]
  exact ⟨rfl,rfl⟩

#print axioms shape
#print axioms total
end FormLang.Architecture.ServicePlatformPaidLog
