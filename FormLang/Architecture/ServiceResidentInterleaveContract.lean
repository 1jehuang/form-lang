import FormLang.Architecture.ServiceResidentInterleavePaths
import FormLang.Architecture.ServiceResidentInterleaveAfter
import FormLang.Architecture.ServiceResidentInterleaveCausal
import FormLang.Architecture.ServiceResidentInterleaveSeparate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

open ServiceResident.Raw (Receipt)

variable {ram cpu plan x ie st d f q u rs}

/-- Classify the actual endpoint, not just the one obtained by deleting
external pulses. In particular the prepared machine retains page marks. -/
theorem Trajectory.observed (boot : Startup.Run ram cpu plan x)
    (a : Trajectory ram x ie st d f) (r : execute x ie st d f q = some (u,rs))
    (endAt : Terminal u) : Endpoint ram x u := by
  rcases a with all | ⟨_,_,park⟩ | ⟨n,t,l,exit⟩
  · obtain ⟨v,z,eq,no⟩ := all q
    rw [r] at eq
    cases eq
    exact False.elim (no endAt)
  · exact False.elim ((park q).2.2 u rs r endAt)
  have time := (l.first q).mp ⟨u,rs,r,endAt⟩
  have eq := l.finish q time
  rw [r] at eq
  have e : u = install (Nonce.Shared.traffic x q).1 t := (Prod.mk.inj (Option.some.inj eq)).1
  rw [e]
  rcases exit with ⟨ok,out⟩ | ⟨h,v,rfl,pc,live⟩
  · exact .inl ⟨ok,(output_install _ _ _).trans out⟩
  · exact .inr ⟨h,overlay _ v,rfl,pc,prepared_overlay live (Enroll.Fabric.traffic_ready boot q)⟩

/-- Pulses arbitrate at the model's step boundaries, not inside a request,
a page walk or the projected interrupt excursion. -/
structure Contract (ram : Bytes) (x : XSt) : Prop where
  receipt : ∀ {inputs st d k j ops tag}, Receipt ram x inputs st d k j ops tag →
    ∀ ie f, Trajectory ram x ie st d f
  everyCut : ∀ {ie st d f q u rs}, execute x ie st d f q = some (u,rs) →
    ∃ v, Cut ram x ie st d f q u rs v
  erasure : ∀ {ie st d f q u rs}, execute x ie st d f q = some (u,rs) →
    (erased u).reverse = (writes resident).take (erased u).length ∧
    (erased u).length ≤ 10243 ∧ memory u = partialWipe resident (source u) (erased u).length
  cleaned : ∀ {ie st d f q u rs}, execute x ie st d f q = some (u,rs) → output x u ≠ none →
    memory u = wipe resident (Nonce.Shared.traffic x q).1 ∧ Cleared (memory u)
  after : ∀ {ie st d f q u rs}, execute x ie st d f q = some (u,rs) → Terminal u → ∀ p,
    (Bus.run x ie st d f p u ≠ none ↔ ticks p = 0) ∧
    (ticks p = 0 → Bus.run x ie st d f p u =
      some (merge (ServiceResidentDma.run resident (events p) (memory u)) u))
  separate : ∀ {ie st d f q u rs p w zs}, execute x ie st d f q = some (u,rs) →
    execute x ie st d f p = some (w,zs) → ticks q = ticks p →
    (Terminal u ↔ Terminal w) ∧ reads u = reads w ∧ cursor u = cursor w ∧
    sent u = sent w ∧ latch u = latch w ∧ erased u = erased w ∧
    output x u = output x w ∧ ∀ k, Safe k → memory u k = memory w k

theorem contract (boot : Startup.Run ram cpu plan x) : Contract ram x := by
  refine ⟨?_,fun r => cut boot r,?_,?_,fun r done => halted boot r done,
    fun r w eq => compare boot r w eq⟩
  · intro inputs st d k j ops tag r
    have set := Prime.setup boot
    exact paths boot (Done.linked boot (Enroll.linked boot set r (Nonce.linked boot set r)))
  · intro ie st d f q u rs r
    obtain ⟨_,c⟩ := cut boot r
    exact c.erasure boot
  · intro ie st d f q u rs r
    obtain ⟨_,c⟩ := cut boot r
    exact c.cleared boot

#print axioms Trajectory.observed
#print axioms Contract
#print axioms contract

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
