import FormLang.Architecture.ServicePilotProbeBoot
import FormLang.Architecture.ServicePilotTickEquality
import FormLang.Architecture.ServicePilotFinalScan

namespace FormLang.Architecture.ServicePilotChargedReplay
open ServicePilotMailbox (calls)
open ServicePilotBootWindow (port)
open ServicePilotRecurring (counter)
open ServicePilotFinalScan (Output Post)
open ServicePilotLiveDecode (bytes)

/-- Replay both charged segments from the same returned probe state. -/
theorem agree {ram x p f plans es es' b mid y n d mid' y' n' d'}
    (h : ServicePilotProbeBoot.Run ram x p f plans es b mid y n d)
    (r : ServicePilotProbeBoot.Run ram x p f plans es' b mid' y' n' d')
    (same : calls port es = calls port es') :
    mid = mid' ∧ y = y' ∧ n = n' ∧ d = d' := by
  obtain ⟨_, _, left, _, _, right, rfl, rfl⟩ := h.body.first
  obtain ⟨_, _, left', _, _, right', rfl, rfl⟩ := r.body.first
  obtain ⟨_, rfl, rfl, rfl⟩ := ServicePilotTickEquality.unique left left'
  rw [same] at right
  obtain ⟨_, rfl, rfl, rfl⟩ := ServicePilotTickEquality.unique right right'
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Diagnostics may differ. Only wiped bytes and public exit observations agree. -/
theorem terminal {ram x p f plans es es' b mid y n d mid' y' n' d'}
    (h : ServicePilotProbeBoot.Run ram x p f plans es b mid y n d)
    (r : ServicePilotProbeBoot.Run ram x p f plans es' b mid' y' n' d')
    (same : calls port es = calls port es')
    {serial : Nat} {ready : Nat → Bool} {o o' : Output}
    (a : Post y 1 (counter mid) serial ready o)
    (b' : Post y' 1 (counter mid') serial ready o') :
    bytes o.out = bytes o'.out ∧ (o.reads, o.status) = (o'.reads, o'.status) ∧
    ∀ q, q < 16 → o.out.r q = o'.out.r q := by
  obtain ⟨rfl, rfl, _, _⟩ := agree h r same
  exact ⟨a.wiped.trans b'.wiped.symm, a.agree b'⟩

#print axioms agree
#print axioms terminal
end FormLang.Architecture.ServicePilotChargedReplay
