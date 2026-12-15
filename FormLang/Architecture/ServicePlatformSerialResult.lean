import FormLang.Architecture.ServicePlatformResult
import FormLang.Architecture.ServicePlatformSerialRow

namespace FormLang.Architecture.ServicePlatformSerialResult

/-- A's consumed serial prefix fixes the entire result through B's saved INT PC. -/
theorem transfer {ram scratch gf lsr s last t f n g row b pc cpu m replies}
    (ok : ServicePlatformResult.run ram scratch gf lsr s last t f n g = some (row,b,pc,cpu,m,replies))
    {other : Nat → Nat} (agree : ∀ k, k < row.reads → other k = lsr k) :
    ServicePlatformResult.run ram scratch gf other s last t f n g = some (row,b,pc,cpu,m,replies) := by
  simp only [ServicePlatformResult.run, ServicePlatformContinueOutcome.run,
    ServicePlatformContinue.run, ServicePlatformExitOutcome.run, ServicePlatformExitTail.run,
    Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at ok ⊢
  obtain ⟨out,⟨call,⟨exit,⟨input,dma,⟨a,y⟩,tail,rfl⟩,resume⟩,job⟩,finish⟩ := ok
  refine ⟨out,⟨call,⟨(a,y,input.2.2),⟨input,dma,(a,y),?_,rfl⟩,resume⟩,job⟩,finish⟩
  obtain ⟨_,_,_,_,rfl⟩ := resume
  obtain ⟨_,_,rfl⟩ := job
  obtain ⟨_,_,eq⟩ := finish
  have rowEq : a = row := congrArg Prod.fst eq
  subst a
  exact (ServicePlatformSerialRow.exact tail agree n).trans (ite_eq_left rfl)

#print axioms transfer
end FormLang.Architecture.ServicePlatformSerialResult
