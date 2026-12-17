import FormLang.Architecture.ServiceResidentExpirationBus

namespace FormLang.Architecture.ServiceResidentWitnessElf.Expiration
open Backend.X64 (XSt)
open BootByteWalk (Bytes)
open Hardware.ServiceDma (Reply)
open ServiceResidentBus (Pulse Sense executeAt ticks ticks_append)
open ServiceResidentWipe (Cleared)

variable {ram : Bytes} {cpu : XSt} {before : List Pulse} {replies : List Reply}

/-- The projected guard frontier includes all clearing stores, even when
readback stops without OUT. Only positive tick extensions are excluded. -/
theorem deadline (cert : Cleanup ram before replies cpu) (ie : Bool) (read : Sense) :
    ∃ k, 10254 ≤ k ∧ k ≤ 20521 ∧ ∀ q : List Pulse,
      (executeAt cpu 0x100629 ie read q ≠ none ↔ ticks q ≤ k) ∧
      (ticks q = k → ∃ u m rs, executeAt cpu 0x100629 ie read q = some (u,m,rs) ∧ Cleared m ∧
        ∀ extra : List Pulse, 0 < ticks extra → executeAt cpu 0x100629 ie read (q++extra) = none) := by
  obtain ⟨n, _, _, bound, cuts⟩ := cert.limit ie read
  refine ⟨10254 + n, Nat.le_add_right _ _, bound, fun q => ⟨(cuts q).1, ?_⟩⟩
  intro atLimit
  have run := (cuts q).2 atLimit
  refine ⟨_, _, _, run, ((cert.everyCut run).late (by omega)).2, ?_⟩
  intro extra positive
  apply Classical.byContradiction
  intro live
  have le := (cuts (q ++ extra)).1.mp live
  rw [ticks_append] at le
  omega

#print axioms deadline
end FormLang.Architecture.ServiceResidentWitnessElf.Expiration
