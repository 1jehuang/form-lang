import FormLang.Architecture.ServiceResidentSharedDefs
import FormLang.Architecture.ServiceResidentPrimeHandoff

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 ServiceResidentBus

/-- Header projection and callee spills leave external slots in place. -/
theorem resumed (x : Backend.X64.XSt) (p : Prime.S) {h : Sys.KResident.Header}
    (valid : h.Valid) (m : BootByteWalk.Bytes) :
    Prime.resumed x (setup m p) h = backing m (Prime.resumed x p h) := by
  let y := Prime.resumed x p h
  suffices eq : (Prime.resumed x (setup m p) h).m.mem = fill m y.m.mem from
    congrArg (fun mem => {y with m := {y.m with mem := mem}}) eq
  funext a
  by_cases keep : Safe a ∨ a % 8 ≠ 0
  · rw [fill, ite_eq_left keep]
    unfold y Prime.resumed
    refine Prologue.spills_congr ?_ a ?_
    · rfl
    apply BootBank.start_congr
    change fill m p.mem a = p.mem a
    rw [fill, ite_eq_left keep]
  have away : a < 0x111000 ∨ 0x11e000 ≤ a := by
    apply Classical.byContradiction
    intro inside
    exact keep (.inl (safe_read (.inr (.inr (by omega)))))
  unfold Prime.resumed
  refine (Prologue.spills_frame ?_ a (by omega)).trans ?_
  · rfl
  refine (BootBank.project_frame valid _ a (by omega) (by omega)).trans ?_
  change fill m p.mem a = fill m y.m.mem a
  simp only [fill, ite_eq_right keep]

#print axioms resumed
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
