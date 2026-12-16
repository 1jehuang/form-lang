import FormLang.Architecture.ServiceResidentDeclineFault
import FormLang.Architecture.ServiceResidentPacked

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)

/-- Stage only the sampled bytes after the tag in the resident projection. -/
def incomplete (s : XSt) (m : Nat) (ps : List (Nat × Bytes)) (lane : Nat) (xs : Bytes) :=
  write (mark (Intake.ingest s (frames ps)) m lane) (base lane + 1) xs

theorem untouched {s : XSt} {m : Nat} {ps : List (Nat × Bytes)} {lane : Nat} {xs : Bytes}
    (lt : lane < 16) (sz : xs.length ≤ 269) :
    let z := mark (Intake.ingest s (frames ps)) m lane
    let u := incomplete s m ps lane xs
    (∀ p, p < base lane + 1 ∨ base lane + 1 + xs.length ≤ p →
      Scrub.Low.byte u p = Scrub.Low.byte z p) ∧
    (∀ i, i < 16 → Scrub.Low.byte u (base i) = Scrub.Low.byte z (base i) ∧
      u.m.mem (0x600400 + 32*i) = z.m.mem (0x600400 + 32*i)) := by
  intro z u
  refine ⟨ServiceResidentPacked.byte_write_frame z (base lane + 1) xs, ?_⟩
  intro i _
  constructor
  · apply ServiceResidentPacked.byte_write_frame
    unfold base
    omega
  · apply ServiceResidentPacked.write_frame
    intro q lo high
    unfold base at high
    unfold cell
    omega

-- Keep the same row bounds as untouched, although byte_write works for any range.
set_option linter.unusedVariables false in
theorem staged {s : XSt} {m : Nat} {ps : List (Nat × Bytes)} {lane : Nat} {xs : Bytes}
    (lt : lane < 16) (sz : xs.length ≤ 269) :
    ∀ i, (hi : i < xs.length) →
      Scrub.Low.byte (incomplete s m ps lane xs) (base lane + 1 + i) = xs[i].toNat :=
  ServiceResidentPacked.byte_write (mark (Intake.ingest s (frames ps)) m lane) (base lane + 1) xs

#print axioms untouched
#print axioms staged

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
