import FormLang.Sys.TsoVerus
import FormLang.Sys.TsoRetry

/-!
# Linked retry paths to the Verus lock trace

One theorem for the checked BIOS prefix, including paths that stop after
any number of failures. `accept` checks the exact branch and call layout.
`Trace` inherits the assumptions on the service hook and competing CPUs in
TsoRetry. `SpinPlan` uses the same total-map contract as spin_projection.rs.
There is no foreign theorem import or assumption of eventual acquisition.
-/
namespace FormLang.Sys.Tso.Linked
open Spin Verus.SpinPlan

private theorem append_run {s t u} (p : Run s t) (q : Run t u) : Run s u := by
  induction p with
  | refl => exact q
  | step a _ ih => exact .step a (ih q)

theorem certificate {base hook bytes i s log done t ps m}
    (accepted : Retry.accept base hook bytes)
    (prefixRun : Run (start ps m) s) (path : Retry.Trace bytes i true 0 s log done t) :
    Reach (start ps m).hw t.hw ∧ Retry.cadence 0 log ∧
    (∃ xs, valid ⟨false,fun _ => .idle⟩ xs ∧ Verus.SpinPlan.run ⟨false,fun _ => .idle⟩ xs = view t) ∧
    inv (view t) ∧ (done = true → (∀ j, t.pc j = .held → i = j) ∧
      readB (buf t.hw i) t.hw.mem Y = t.value) := by
  have all := append_run prefixRun (Retry.projects accepted path).1
  have sc := refine all (init_inv ps m)
  rw [initial] at sc
  exact ⟨all.reach, Retry.service_cadence accepted path, sc, verified all,
    (Retry.retry_safe accepted prefixRun path).2.2.2⟩

/-- Nonvacuous instance for every accepted image. CPU 1 loses a CAS,
then wins and reads the value published by CPU 0. -/
theorem observed {base hook bytes} (accepted : Retry.accept base hook bytes) :
    ∃ s t, Run Retry.race s ∧ Retry.Trace bytes 1 true 0 s [false] true t ∧
      inv (view t) ∧ t.pc 1 = .held ∧ readB (buf t.hw 1) t.hw.mem Y = 1 := by
  obtain ⟨s,p,t,r,held,value⟩ := Retry.retry_observed accepted
  have cert := certificate accepted p r
  refine ⟨s,t,p,r,cert.2.2.2.1,held,?_⟩
  have e : buf t.hw 1 = [] := by
    suffices ∀ {f n a log done u}, Retry.Trace bytes 1 f n a log done u →
        done = true → buf u.hw 1 = [] from this r rfl
    intro f n a log done u path
    induction path with
    | stop => simp
    | retry _ _ _ _ ih => exact ih
    | exit ready _ => simp [Retry.retire,advance,buf,ready.valid]
  simp [e,readB,value]

end FormLang.Sys.Tso.Linked
