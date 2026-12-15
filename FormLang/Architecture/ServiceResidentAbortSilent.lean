import FormLang.Architecture.ServiceResidentAbortCausal
import FormLang.Architecture.ServiceResidentAbortWalk

namespace FormLang.Architecture.ServiceResident.Abort
open ServiceResidentWitnessElf
open ServiceResidentWitnessElf.Traffic

/-- Once a successful prefix reaches a permanently quiet idle, no suffix can run. -/
theorem blocked {s : ServicePilotWirePoll.Status} {i pre k b ops}
    (front : Traffic.Walk s i pre k true pre) (quiet : ∀ n, Traffic.Quiet s false k n) :
    ∀ j pass xs, ¬Traffic.Walk s i (pre ++ Traffic.Op.idle b :: ops) j pass xs := by
  induction pre generalizing i with
  | nil =>
    cases front
    intro j pass xs run
    cases run with
    | stop p => exact no_idle_timeout rfl quiet p
    | move p _ => exact no_idle_timeout rfl quiet p
  | cons op pre ih =>
    cases front with
    | move p rest =>
      intro j pass xs run
      cases run with
      | stop q => cases (p.unique q).2
      | move q tail =>
        obtain ⟨rfl, _⟩ := p.unique q
        exact ih rest _ _ _ tail

/-- A missing result must be caused by a reachable idle, never a bounded transfer. -/
theorem stuck {s : ServicePilotWirePoll.Status} {i ops}
    (missing : ∀ j pass xs, ¬Traffic.Walk s i ops j pass xs) :
    ∃ pre b tail k, ops = pre ++ Traffic.Op.idle b :: tail ∧
      Traffic.Walk s i pre k true pre ∧ ∀ n, Traffic.Quiet s false k n := by
  induction ops generalizing i with
  | nil => exact False.elim (missing _ _ _ (.done i))
  | cons op ops ih =>
    by_cases step : ∃ j pass, Poll s i op j pass
    · obtain ⟨j, pass, p⟩ := step
      cases pass with
      | false => exact False.elim (missing _ _ _ (.stop p))
      | true =>
        obtain ⟨pre, b, tail, k, rfl, front, quiet⟩ :=
          ih (i := j) fun _ _ _ run => missing _ _ _ (.move p run)
        exact ⟨op :: pre, b, tail, k, rfl, .move p front, quiet⟩
    cases op with
    | idle b => exact ⟨[], b, ops, i, rfl, .done i, (idle s i b).resolve_right step⟩
    | rx | tx => exact False.elim (step ⟨_, _, (Prod.eta _).symm⟩)

#print axioms blocked
#print axioms stuck

end FormLang.Architecture.ServiceResident.Abort
