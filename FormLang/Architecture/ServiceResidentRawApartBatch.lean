import FormLang.Architecture.ServiceResidentRawFork

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

theorem batch_apart {h s b c} (ok : Batch.Valid h s b) (other : Batch.Valid h s c) :
    b = c ∨ Fork (Traffic.intake b) (Traffic.intake c) := by
  by_cases eq : b = c
  · exact .inl eq
  right
  apply Apart.intake (u := b.bytes) (v := c.bytes)
  intro l r same
  have a : readBatch h s (b.bytes ++ l) = some (b,l) := readBatch_iff.mpr ⟨ok,rfl⟩
  have d : readBatch h s (b.bytes ++ l) = some (c,r) := readBatch_iff.mpr ⟨other,same⟩
  exact eq (congrArg Prod.fst (Option.some.inj (a.symm.trans d)))

private theorem rejected {h s b} {u : Sys.KResident.Bytes}
    (fail : ∀ l, readBatch h s (u ++ l) = none) (ok : Batch.Valid h s b) :
    Fork (intake u) (Traffic.intake b) := by
  apply Apart.intake (v := b.bytes)
  intro l r same
  have a : readBatch h s (u ++ l) = some (b,r) := readBatch_iff.mpr ⟨ok,same⟩
  rw [fail] at a
  contradiction

theorem mask_batch {h : Header} {s b m} (fit : m < 2^16) (off : m &&& h.enabled ≠ m)
    (ok : Batch.Valid h s b) : Fork (masked m) (Traffic.intake b) := by
  exact rejected (outside fit off s) ok

theorem wide_batch {h s b m ps lane len} (bad : Oversize h m ps lane len)
    (ok : Batch.Valid h s b) : Fork (wide m ps len) (Traffic.intake b) := by
  have fork := rejected (bad.none s) ok
  change Fork (.idle (UInt8.ofNat m) :: Traffic.receive
    ((⟨m,ps⟩ : Batch).bytes.tail ++ putLE 2 len)) _ at fork
  rw [Traffic.receive, List.map_append] at fork
  exact fork

theorem stop_batch {h s b} (ok : Batch.Valid h s b) : Fork (masked 0) (Traffic.intake b) := by
  apply rejected (u := putLE 2 0) _ ok
  intro l
  simp [readBatch, getLE_putLE 2 0 l (by decide)]

#print axioms batch_apart
#print axioms mask_batch
#print axioms wide_batch
#print axioms stop_batch
end FormLang.Architecture.ServiceResident.Raw
