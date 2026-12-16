import FormLang.Architecture.ServiceResidentInterleaveView
import FormLang.Architecture.ServiceResidentInterleaveInstall
import FormLang.Architecture.ServiceResidentInterleaveLatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f q u rs v}

theorem Cut.writeback (c : Cut ram x ie st d f q u rs v) (boot : Startup.Run ram cpu plan x)
    (e : ServiceResidentDma.Event) :
    let m := (ServiceResidentDma.run resident [e] (memory u)).1
    memory (install m u) = m := by
  have ready := (ServiceResidentDma.history c.frame.ready (events q)).1
  rw [c.exact] at ready
  intro m
  have eq : memory (install m u) = blend (memory u) m := by
    rw [c.state,twice,memory_install boot c.frame.path,memory_install boot c.frame.path]
    funext a
    unfold blend
    split <;> rfl
  rw [eq]
  funext a
  unfold blend
  split
  · next h => exact (invariant ready [e] a h).symm
  · rfl

theorem Cut.erasure (c : Cut ram x ie st d f q u rs v) (boot : Startup.Run ram cpu plan x) :
    (erased u).reverse = (writes resident).take (erased u).length ∧
    (erased u).length ≤ 10243 ∧ memory u = partialWipe resident (source u) (erased u).length := by
  rw [c.pending.2.2.2.2]
  obtain ⟨pref, bound, mem⟩ := c.frame.erasure
  refine ⟨pref, bound, ?_⟩
  rw [c.state, memory_install boot c.frame.path, source_install, mem]
  funext a
  by_cases h : Safe a
  · simp only [partialWipe, erase_exact, blend, ite_eq_left h]
  · rw [(prefix_bounds Return.wipeCode _ _).2 a (mt safe_write h)]
    simp only [blend, ite_eq_right h]

#print axioms Cut.writeback
#print axioms Cut.erasure
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
