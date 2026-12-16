import FormLang.Architecture.ServiceResidentSharedCut

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Backend.X64 (XSt)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes word)
open ServicePilotWirePoll (Status)

variable {ram cpu plan x ie st d n t}

/-- Nondeterministic external delays do not change the first completed CPU
cut. If there are no further ticks, the devices may keep running after it. -/
structure Limit (x : XSt) (ie : Bool) (st d : Status) (n : Nat) (t : State) : Prop where
  trace : Timeline x ie st d n t
  accepted : ∀ q, execute x ie st d q ≠ none ↔ ticks q ≤ n
  first : ∀ q, (∃ u rs, execute x ie st d q = some (u,rs) ∧ Done u) ↔ ticks q = n
  finish : ∀ q, ticks q = n → execute x ie st d q = some (merge (traffic x q) t)
  continueAt : ∀ {q u rs}, execute x ie st d q = some (u,rs) →
    ∀ r, ticks q + ticks r = n → ∃ more, Shared.run x ie st d r u =
      some (install (traffic x (q++r)).1 t,more) ∧ rs ++ more = (traffic x (q++r)).2

theorem limit (boot : Startup.Run ram cpu plan x) (h : Timeline x ie st d n t) :
    Limit x ie st d n t := by
  have last (q : List Pulse) (eq : ticks q = n) :
      execute x ie st d q = some (merge (traffic x q) t) := by
    rw [factor boot,eq,h.actual]; rfl
  refine ⟨h,?_,?_,last,?_⟩
  · intro q
    rw [factor boot]
    by_cases le : ticks q ≤ n
    · obtain ⟨u,r,_⟩ := h.cuts _ le
      rw [r]
      exact iff_of_true (by simp) le
    · rw [h.past _ (by omega)]
      exact iff_of_false (by simp) le
  · intro q
    constructor
    · rintro ⟨u,rs,run,done⟩
      obtain ⟨v,c⟩ := cut boot run
      exact (h.exact _).mp ⟨v,c.path,(effect _ _).1.mp (c.state ▸ done)⟩
    · intro eq
      exact ⟨_,_,last q eq,(effect _ _).1.mpr h.done⟩
  · intro q u rs path r time
    have all := last (q++r) ((ticks_append _ _).trans time)
    unfold execute at path all
    rw [Shared.join,path] at all
    simp only [bind,Option.bind] at all
    cases e : Shared.run x ie st d r u with
    | none => rw [e] at all; contradiction
    | some out =>
      obtain ⟨v,more⟩ := out
      rw [e] at all
      have both := Prod.mk.inj (Option.some.inj all)
      exact ⟨more,congrArg some (congrArg (fun z => (z,more)) both.1),both.2⟩

#print axioms limit
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
