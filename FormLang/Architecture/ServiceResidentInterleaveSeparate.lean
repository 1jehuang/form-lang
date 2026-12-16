import FormLang.Architecture.ServiceResidentInterleaveFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Equal tick counts suffice for the fixed 64-bit resident projection,
even when external requests and replies differ. -/
theorem compare {ram cpu plan x ie st d f q u rs p w zs}
    (boot : Startup.Run ram cpu plan x)
    (a : execute x ie st d f q = some (u,rs))
    (b : execute x ie st d f p = some (w,zs)) (clock : ticks q = ticks p) :
    (Terminal u ↔ Terminal w) ∧ reads u = reads w ∧ cursor u = cursor w ∧
    sent u = sent w ∧ latch u = latch w ∧ erased u = erased w ∧
    output x u = output x w ∧ ∀ k, Safe k → memory u k = memory w k := by
  obtain ⟨v, left⟩ := cut boot a
  obtain ⟨z, right⟩ := cut boot b
  have path := left.path
  rw [clock, right.path] at path
  have same := Option.some.inj path
  subst z
  obtain ⟨lr, lc, ls, ll, le⟩ := left.pending
  obtain ⟨rr, rc, rs', rl, re⟩ := right.pending
  refine ⟨?_, lr.trans rr.symm, lc.trans rc.symm, ls.trans rs'.symm,
    ll.trans rl.symm, le.trans re.symm, ?_, ?_⟩
  · rw [left.state, right.state, terminal, terminal]
  · rw [left.state, right.state, output_install, output_install]
  · intro k safe
    rw [left.state, right.state, memory_install boot left.frame.path,
      memory_install boot right.frame.path]
    simp only [blend, ite_eq_left safe]

#print axioms compare

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
