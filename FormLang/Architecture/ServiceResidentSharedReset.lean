import FormLang.Architecture.ServiceResidentSharedCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open ServiceResidentWipe ServiceResidentBus
open ServicePilotLiveDecode (bytes)

private theorem finished {w ie s} (a : Wiping w ie s) (sent : s.out ≠ none) :
    Scrub.ram (bytes w) s.stores = wipe resident (bytes w) := by
  obtain ⟨j, run⟩ := a.part
  have exec := a.map.steps ie
  rw [((exec.exact j s sent).mp run).2]
  exact exec.cleared.1

private theorem terminal {x ie st d v m} (path : Reached x ie st d v)
    (done : Done v) (no : ∀ p s, install m v ≠ .intake p s)
    (gone : ∀ p s, install m v ≠ .prior (.serial p s)) :
    v.memory = wipe resident v.source := by
  cases path with
  | setup _ => exact False.elim done
  | serial _ _ => exact False.elim (gone _ _ rfl)
  | intake _ _ => exact False.elim (no _ _ rfl)
  | scrub _ a | refusal _ _ _ a =>
    have eq := finished a done
    exact eq

/-- After either failure path finishes, the only difference from replaying
external events alone is the complete resident wipe. -/
theorem Cut.cleared {ram x ie st d q u rs v} (c : Cut ram x ie st d q u rs v)
    (done : Done u) (no : ∀ p s, u ≠ .intake p s) (gone : ∀ p s, u ≠ .prior (.serial p s)) :
    u.memory = wipe resident (traffic x q).1 ∧ Cleared u.memory := by
  rw [c.state] at done no gone
  have wiped := terminal c.frame.path ((effect _ _).1.mp done) no gone
  have ready : ServiceResidentPages.Ready resident (Prime.image x.m.mem) :=
    ready_frame c.frame.ready fun a off => (c.frame.fixed a off).symm
  suffices eq : u.memory = wipe resident (traffic x q).1 by
    rw [eq]
    exact ⟨rfl, ServiceResidentWipe.cleared Return.wipeCode _⟩
  rw [c.state, memory c.frame.path]
  funext a
  rw [ServiceResidentWipe.exact Return.wipeCode]
  unfold blend
  by_cases h : Written a
  · rw [ite_eq_left (safe_write h), wiped, ServiceResidentWipe.exact Return.wipeCode,
      ite_eq_left h, ite_eq_left h]
  rw [ite_eq_right h]
  split
  · next safe => exact (c.frame.fixed a h).trans (invariant ready (events q) a safe).symm
  · rfl

#print axioms Cut.cleared
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
