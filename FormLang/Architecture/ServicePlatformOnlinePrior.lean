import FormLang.Architecture.ServicePlatformOnlineDone
import FormLang.Architecture.ServicePlatformReplayTerminal
import FormLang.Architecture.ServicePlatformBootRun
import FormLang.Architecture.ServicePlatformInstallPrice
import FormLang.Architecture.ServicePlatformPaidSafety

namespace FormLang.Architecture.ServicePlatformOnlinePrior
open ServicePlatformBootRun (World Valid)

/-- At a reachable paid endpoint, every successful DONE cut has the same budget. -/
theorem prior {w : World} {n l i r u} (valid : Valid w)
    (paid : ServicePlatformReplayTerminal.paid w.start.1 w.scratch w.gf w.lsr w.s w.last w.t
      60 n 62 l 0x100049 = some r)
    (ok : ServicePlatformDoneStop.attempt w.lsr i (ServicePlatformDoneLive.start r) = some u) :
    ∀ j, j < i → ServicePlatformDoneStop.attempt w.lsr j (ServicePlatformDoneLive.start r) = none := by
  rw [ServicePlatformReplayTerminal.paid_eq valid.handoff] at paid
  obtain ⟨_,start⟩ := ServicePlatformInstallPrice.uniform valid.handoff
  have budget : ∀ {k v}, ServicePlatformDoneStop.attempt w.lsr k (ServicePlatformDoneLive.start r) =
      some v → ServicePlatformPaidSafety.Budget w.lsr v.reads n l k := by
    intro k v hit
    have ran : ServicePlatformPaidTerminal.run w.start.1 w.scratch w.gf w.lsr w.s w.last w.t
        60 n 62 l k = some (v,r.replies) := by
      rw [ServicePlatformPaidTerminal.run,paid]
      simp [hit]
    exact (ServicePlatformPaidSafety.safe valid.handoff (start w.initial w.gf) ran).budget
  intro j lt
  cases earlier : ServicePlatformDoneStop.attempt w.lsr j (ServicePlatformDoneLive.start r) with
  | none => rfl
  | some v =>
    exact (Nat.ne_of_lt lt (ServicePlatformPaidSafety.fixed (budget earlier) (budget ok)).2.2.2).elim

#print axioms prior
end FormLang.Architecture.ServicePlatformOnlinePrior
