import FormLang.Architecture.ServiceResidentFabricCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open ServicePilotLiveDecode (bytes)

private theorem finished {w ie s} (a : Nonce.Wiping w ie s) (sent : s.out ≠ none) :
    Scrub.ram (bytes w) s.stores = wipe resident (bytes w) := by
  obtain ⟨j, run⟩ := a.part
  have exec := a.map.steps ie
  rw [((exec.exact j s sent).mp run).2]
  exact exec.cleared.1

private theorem terminal {x ie st d v m} (path : Reached x ie st d v)
    (done : Done v) (refusal : ∃ w s, (install m v).cleaned x = some (w,s)) :
    memory v = wipe resident (source v) := by
  obtain ⟨w,s,h⟩ := refusal
  cases path with
  | header => cases h
  | refusal _ a => have eq := finished a done; exact eq
  | prior _ r =>
    cases r with
    | setup | serial | intake => cases h
    | scrub _ a | refusal _ _ _ a => have eq := finished a done; exact eq

/-- On a completed refusal the only change to external history is the resident wipe. -/
theorem Cut.cleared {ram x ie st d q u rs v} (c : Cut ram x ie st d q u rs v)
    (done : Done u) (refusal : ∃ w s, u.cleaned x = some (w,s)) :
    memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u) := by
  rw [c.state] at done refusal
  have wiped := terminal c.frame.path ((effect _ _).1.mp done) refusal
  have ready : ServiceResidentPages.Ready resident (Prime.image x.m.mem) :=
    ready_frame c.frame.ready fun a off => (c.frame.fixed a off).symm
  suffices eq : memory u = wipe resident (Nonce.Shared.traffic x q).1 by
    rw [eq]
    exact ⟨rfl, ServiceResidentWipe.cleared Return.wipeCode _⟩
  rw [c.state, memory_install c.frame.path]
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
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
