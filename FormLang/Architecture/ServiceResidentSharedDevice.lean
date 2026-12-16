import FormLang.Architecture.ServiceResidentSharedDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
open Hardware.ServiceDma (AgreeOutside run_agree preserved)
open ServiceResidentDma (reserved)

/-- A checked sequential request commutes with replacing safe bytes, reply included. -/
theorem device (c m : BootByteWalk.Bytes)
    (r : Hardware.ServiceDma.Request ServiceResidentDma.reserved) :
    Hardware.ServiceDma.step r (blend c m) =
      (blend c (Hardware.ServiceDma.step r m).1, (Hardware.ServiceDma.step r m).2) := by
  have outside (n : BootByteWalk.Bytes) : AgreeOutside reserved (blend c n) n := by
    intro a ha
    exact ite_eq_right (fun h => ha h.1)
  obtain ⟨post, replies⟩ := run_agree [r] (outside m)
  refine Prod.ext (funext fun a => ?_) (List.cons.inj replies).1
  by_cases h : reserved a
  · have keep (n : BootByteWalk.Bytes) : (Hardware.ServiceDma.step r n).1 a = n a :=
      preserved (before := n) ⟨[r], rfl⟩ a h
    change (Hardware.ServiceDma.step r (blend c m)).1 a = blend c (Hardware.ServiceDma.step r m).1 a
    rw [keep, blend, blend, keep]
  · exact (post a h).trans (outside (Hardware.ServiceDma.step r m).1 a h).symm

#print axioms device
end FormLang.Architecture.ServiceResidentWitnessElf.Nonce.Shared
