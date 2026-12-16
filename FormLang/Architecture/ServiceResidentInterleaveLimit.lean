import FormLang.Architecture.ServiceResidentInterleaveFactor

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

variable {ram cpu plan x ie st d f n t}

/-- In the fixed 64-bit resident projection, device pulses preserve the first
terminal CPU cut. A continuation starts from the actual mixed prefix state. -/
structure Limit (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (n : Nat) (t : State) : Prop where
  trace : Finished x ie st d f n t
  accepted : ∀ q, execute x ie st d f q ≠ none ↔ ticks q ≤ n
  first : ∀ q, (∃ u rs, execute x ie st d f q = some (u,rs) ∧ Terminal u) ↔ ticks q = n
  finish : ∀ q, ticks q = n → execute x ie st d f q = some (merge (Nonce.Shared.traffic x q) t)
  continueAt : ∀ {q u rs}, execute x ie st d f q = some (u,rs) →
    ∀ r, ticks q + ticks r = n → ∃ more, Bus.run x ie st d f r u =
      some (install (Nonce.Shared.traffic x (q++r)).1 t,more) ∧ rs ++ more = (Nonce.Shared.traffic x (q++r)).2

theorem limit (boot : Startup.Run ram cpu plan x) (h : Finished x ie st d f n t) :
    Limit x ie st d f n t := by
  have last (q : List Pulse) (eq : ticks q = n) :
      execute x ie st d f q = some (merge (Nonce.Shared.traffic x q) t) := by
    rw [Bus.factor boot,eq,h.actual]; rfl
  refine ⟨h,?_,?_,last,?_⟩
  · intro q
    rw [Bus.factor boot]
    by_cases le : ticks q ≤ n
    · obtain ⟨u,r,_⟩ := h.cuts _ le
      rw [r]
      exact iff_of_true (by simp) le
    · rw [h.past _ (by omega)]
      exact iff_of_false (by simp) le
  · intro q
    constructor
    · rintro ⟨u,rs,run,done⟩
      obtain ⟨v,c⟩ := Bus.cut boot run
      exact (h.unique _).mp ⟨v,c.path,(terminal _ _).mp (c.state ▸ done)⟩
    · intro eq
      exact ⟨_,_,last q eq,(terminal _ _).mpr h.done⟩
  · intro q u rs path r time
    have all := last (q++r) ((ticks_append _ _).trans time)
    unfold execute at path all
    rw [Bus.join,path] at all
    simp only [bind,Option.bind] at all
    cases e : Bus.run x ie st d f r u with
    | none => rw [e] at all; contradiction
    | some out =>
      obtain ⟨v,more⟩ := out
      rw [e] at all
      have both := Prod.mk.inj (Option.some.inj all)
      exact ⟨more,congrArg some (congrArg (fun z => (z,more)) both.1),both.2⟩

#print axioms Limit
#print axioms limit
end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
