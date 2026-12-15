import FormLang.Architecture.ServiceResidentAbortIdle
import FormLang.Architecture.ServiceResidentAbortHeaderSites
import FormLang.Architecture.ServiceResidentAbortMask

namespace FormLang.Architecture.ServiceResident.Raw
open Sys.KResident ServiceResidentWitnessElf

/-- Projected controller bytes and relative targets, not execution or liveness.
`intake.validMask` includes the JNE to `intake.refusal` for disallowed bits. -/
structure Guards (u : Traffic.Reader) : Prop where
  header : Abort.headerReturns u = true
  intake : Abort.IntakeSites u
  nonce : u 0x25b 8 = 0x00ffffd1a53d8348 ∧ u 0x263 1 = 0x74 ∧ Traffic.rel8 u 0x263 = 0x203
  enabled : u 0x2c9 4 = 0x74f68566 ∧ Traffic.rel8 u 0x2cc = 0x2f3
  size : u 0x7b8 7 = 0xc0b60ffe57b60f ∧ u 0x7bf 5 = 0xd00108e0c1
  overlong : u 0x7c4 1 = 0x3d ∧ u 0x7c5 4 = 268 ∧ u 0x7c9 2 = 0x870f ∧
    Traffic.rel32 u 0x7ca = 0x450

theorem guards : Guards (Traffic.read resident) := by
  refine ⟨(Abort.header_site 0 0 (by decide)).bytes, Abort.intake_sites, ?_, ?_, ?_, ?_⟩
  all_goals
    unfold Traffic.read
    simp only [residentView.le]
    decide +kernel

/-- Only the incoming word is width restricted. -/
theorem subset {m enabled : Nat} (small : m < 2^16) :
    Abort.seed enabled m = 0 ↔ m &&& enabled = m := by
  have fits : m < 2^32 := Nat.lt_trans small (by decide)
  unfold Abort.seed
  rw [Nat.mod_eq_of_lt fits]
  constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro i <;>
    have bit := congrArg (fun n : Nat => n.testBit i) h
  all_goals
    by_cases on : m.testBit i = true
    · have lo : i < 32 := by
        apply Nat.lt_of_not_ge
        intro hi
        have off := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le fits
          (Nat.pow_le_pow_right (by decide) hi))
        simp [on] at off
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_two_pow_sub_one] at bit ⊢
      simp [lo, on] at bit ⊢
      exact bit
    · simp [Nat.testBit_and, on]

#print axioms guards
#print axioms subset
end FormLang.Architecture.ServiceResident.Raw
