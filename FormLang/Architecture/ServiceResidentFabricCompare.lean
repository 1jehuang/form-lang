import FormLang.Architecture.ServiceResidentFabricCausal
import FormLang.Architecture.ServiceResidentFabricObserve

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Equal CPU pulse counts synchronize resident observations despite unrelated traffic. -/
theorem compare {ram cpu plan x ie st d q u rs p w zs} (boot : Startup.Run ram cpu plan x)
    (a : execute x ie st d q = some (u,rs)) (b : execute x ie st d p = some (w,zs))
    (clock : ticks q = ticks p) :
    (Done u ↔ Done w) ∧ reads u = reads w ∧ cursor u = cursor w ∧ u.sent = w.sent ∧
    latch u = latch w ∧ erased u = erased w ∧ ∀ k, Safe k → memory u k = memory w k := by
  obtain ⟨v,c⟩ := cut boot a
  obtain ⟨z,g⟩ := cut boot b
  have path := c.path
  rw [clock, g.path] at path
  have same : z = v := Option.some.inj path
  subst z
  obtain ⟨r,s,t,l,e⟩ := c.pending
  obtain ⟨r',s',t',l',e'⟩ := g.pending
  refine ⟨?_, r.trans r'.symm, s.trans s'.symm, t.trans t'.symm, l.trans l'.symm,
    e.trans e'.symm, ?_⟩
  · rw [c.state, g.state, (effect _ v).1, (effect _ v).1]
  · intro k hk
    rw [c.state, g.state, memory_install c.frame.path, memory_install c.frame.path]
    simp only [blend, ite_eq_left hk]

#print axioms compare
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
