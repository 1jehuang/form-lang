import FormLang.Architecture.ServiceResidentPermitDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
open Sys.KReady.Progress (Call Round)
variable {ram f nonce st d j ops x e a v bank fs t n z}
variable {origin : XSt} {c : Call} {gs : List Entry} {y : XSt}
variable {u w : Status} {k : Nat}
variable {r : Notify.Row ram origin f nonce st d j ops x e c [] a v bank fs t n z} {irq : Mask.Supply}
variable {s : S} {b : Notify.Phase}
variable {enabled m lo hi : Nat} {q : S} {ie : Bool}

private theorem owner_bit {m i : Nat} : i ∈ Sys.KResident.owners m ↔
    i < 16 ∧ m.testBit i = true := by
  simp only [Sys.KResident.owners, List.mem_filter, List.mem_range, bne_iff_ne,
    Sys.KReady.Progress.maskFlag_ne]

theorem denied_iff (a : Transmit.Slot) (w : Status) (enabled : Nat) :
    requested a w &&& enabled ≠ requested a w ↔
    ∃ i ∈ Sys.KResident.owners (requested a w), i ∉ Sys.KResident.owners enabled := by
  constructor
  · intro denied
    apply Classical.byContradiction
    intro none
    apply denied
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    cases bit : (requested a w).testBit i with
    | false => simp
    | true =>
      have bound : i < 16 := by
        apply Nat.lt_of_not_ge
        intro ge
        have small : requested a w < 2^16 := Mask.small _ _
        have zero := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le small
          (Nat.pow_le_pow_right (by decide) ge))
        simp [bit] at zero
      have yes : i ∈ Sys.KResident.owners enabled := Classical.byContradiction fun no =>
        none ⟨i, owner_bit.mpr ⟨bound, bit⟩, no⟩
      simp [(owner_bit.mp yes).2]
  · rintro ⟨i, sel, no⟩ eq
    obtain ⟨bound, bit⟩ := owner_bit.mp sel
    have both := congrArg (fun m : Nat => m.testBit i) eq
    apply no
    exact owner_bit.mpr ⟨bound, by simpa [Nat.testBit_and, bit] using both⟩

theorem Accepted.owner (h : Accepted r enabled u w irq k q) {i : Nat}
    (sel : i ∈ Sys.KResident.owners (requested a w)) :
    i < 16 ∧ i ∈ Sys.KResident.owners enabled := by
  refine ⟨(owner_bit.mp sel).1, Classical.byContradiction fun no => ?_⟩
  exact (denied_iff a w enabled).mpr ⟨i, sel, no⟩ h.subset

#print axioms denied_iff
#print axioms Accepted.owner

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
