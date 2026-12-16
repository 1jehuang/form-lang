import FormLang.Architecture.ServiceResidentDmaWalk
import FormLang.Architecture.ServiceResidentScrubStep

namespace FormLang.Architecture.ServiceResidentBus
open ServiceResidentWipe ServiceResidentWipe.Scrub
open Hardware.ServiceDma (AgreeOutside run_agree preserved step)
open ServiceResidentDma (reserved)

/-- In the sequential projection, moving a checked request past the recorded
zero stores changes neither its reply nor the resulting memory. -/
theorem device {m : BootByteWalk.Bytes} {ws : List Nat}
    (covered : ∀ a, Covers ws.reverse a → Written a)
    (r : Hardware.ServiceDma.Request ServiceResidentDma.reserved) :
    Hardware.ServiceDma.step r (ram m ws) =
      (ram (Hardware.ServiceDma.step r m).1 ws, (Hardware.ServiceDma.step r m).2) := by
  have outside (n : BootByteWalk.Bytes) : AgreeOutside reserved (ram n ws) n := by
    intro a ha
    have miss : ¬ Covers ws.reverse a := by
      intro hit
      have hw := covered a hit
      unfold Written Scanned at hw
      unfold reserved at ha
      omega
    rw [ram, erase_exact, ite_eq_right miss]
  obtain ⟨post, replies⟩ := run_agree [r] (outside m)
  refine Prod.ext (funext fun a => ?_) (List.cons.inj replies).1
  by_cases h : reserved a
  · have keep (n : BootByteWalk.Bytes) : (step r n).1 a = n a :=
      preserved (before := n) ⟨[r], rfl⟩ a h
    change (step r (ram m ws)).1 a = ram (step r m).1 ws a
    rw [keep, ram, ram, erase_exact, erase_exact, keep]
  · exact (post a h).trans (outside (step r m).1 a h).symm

#print axioms device
end FormLang.Architecture.ServiceResidentBus
