import FormLang.Architecture.ServiceResidentScrubCheck

/-! Endpoint observations in the resident fixed instruction projection only. -/
namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootByteWalk (Bytes)

theorem final_words {b} (h : check b) (r : Regs) (c : Bool) :
    let u := final b r c
    u.pc = 0x11e0b0 ∧ u.out = some (0xf4, codeFor c) ∧ u.zf = true ∧ u.df = false ∧
    u.ie = false ∧ ∀ q, q < 16 → u.r q =
      if q = 0 then codeFor c else if q = 4 then 0x11b020 else 0 := by
  have status : endRegs (stage r (codeFor c)) 3 % 2^32 = codeFor c := by cases c <;> rfl
  simp only [final, result, status, true_and]
  intro q hq
  rw [registers h _ _ q hq, status]

theorem final_same {b} (h : check b) (r g : Regs) (c : Bool) (m v : Bytes)
    (same : ∀ a, ¬ Written a → m a = v a) :
    let s := final b r c
    let t := final b g c
    (∀ q, q < 16 → s.r q = t.r q) ∧ s.stores = t.stores ∧ s.probes = t.probes ∧
    s.out = t.out ∧ ram m s.stores = ram v t.stores := by
  obtain ⟨_, outR, _, _, _, wordsR⟩ := final_words h r c
  obtain ⟨_, outG, _, _, _, wordsG⟩ := final_words h g c
  refine ⟨fun q hq => (wordsR q hq).trans (wordsG q hq).symm, rfl, rfl,
    outR.trans outG.symm, ?_⟩
  simp only [final, result, ram, List.reverse_reverse]
  change wipe b m = wipe b v
  funext a
  rw [ServiceResidentWipe.exact h, ServiceResidentWipe.exact h]
  split
  · rfl
  · exact same a ‹_›

#print axioms final_words
#print axioms final_same
end FormLang.Architecture.ServiceResidentWipe.Scrub
