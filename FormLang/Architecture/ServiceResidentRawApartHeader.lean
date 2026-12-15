import FormLang.Architecture.ServiceResidentRawFork

/-! Separation of projected startup traffic, before polling. -/
namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

private theorem short_nonce {n : Nat} (nf : n < 2^64) (l : Bytes) :
    ∃ t, getLE 8 (short n ++ l) = some (n, t) := by
  unfold short
  split
  · subst n
    exact ⟨l, getLE_putLE 8 0 l nf⟩
  · rw [List.append_assoc]
    exact ⟨_, getLE_putLE 8 n _ nf⟩

theorem short_apart {n m} (nf : n < 2^64) (mf : m < 2^64) :
    greet n = greet m ∨ Fork (greet n) (greet m) := by
  by_cases e : n = m
  · exact .inl (congrArg greet e)
  have apart : Apart (short n) (short m) := by
    intro l r same
    obtain ⟨_, x⟩ := short_nonce nf l
    obtain ⟨_, y⟩ := short_nonce mf r
    rw [same, y] at x
    exact e (congrArg Prod.fst (Option.some.inj x.symm))
  exact .inr (apart.rx.prepend _)

theorem short_good {n h} (nf : n < 2^64) (ok : Header.Valid h) :
    Fork (greet n) (Traffic.startup h) := by
  have apart : Apart (short n) h.bytes := by
    intro l r same
    have x := noHeader nf l
    have y : readHeader (h.bytes ++ r) = some (h, r) := readHeader_iff.mpr ⟨ok, rfl⟩
    rw [same, y] at x
    contradiction
  unfold Traffic.startup greet
  rw [List.append_assoc]
  refine Fork.prepend ?_ _
  simpa only [List.append_nil] using
    apart.rx.suffix [] (Traffic.send ("READY".toUTF8.toList ++ putLE 8 h.nonce))

theorem good_apart {h g} (a : Header.Valid h) (b : Header.Valid g) :
    h = g ∨ Fork (Traffic.startup h) (Traffic.startup g) := by
  by_cases e : h = g
  · exact .inl e
  have apart : Apart h.bytes g.bytes := by
    intro l r same
    have x : readHeader (h.bytes ++ l) = some (h, l) := readHeader_iff.mpr ⟨a, rfl⟩
    have y : readHeader (g.bytes ++ r) = some (g, r) := readHeader_iff.mpr ⟨b, rfl⟩
    rw [same, y] at x
    exact e (congrArg Prod.fst (Option.some.inj x.symm))
  exact .inr ((apart.rx.prepend _).suffix _ _)

#print axioms short_apart
#print axioms short_good
#print axioms good_apart
end FormLang.Architecture.ServiceResident.Raw
