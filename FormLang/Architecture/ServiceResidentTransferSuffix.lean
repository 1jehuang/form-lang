import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- The fixed 64-bit staging suffix reads the slot input, spills to its
stack frame and executes the linked CALL, including its return push. -/
theorem suffix {i : Nat} {q : Request} {x : XSt} (ptr : x.r 1 = data i)
    (b : i < 16) (sp : x.r RSP = 0x11af90) :
    ∃ c, Path i q 0x11e6e8 x 0x10040f c 10 := by
  refine ⟨_, .step sites.base rfl trivial (.step sites.arg rfl ?_
    (.step sites.len rfl trivial (.step sites.gas rfl trivial (.step sites.shr rfl trivial
    (.step sites.save9 rfl ?_ (.step sites.ptr rfl trivial (.step sites.save8 rfl ?_
    (.step sites.save10 rfl ?_ (.step sites.call rfl ?_ .done)))))))))⟩
  · apply Or.inl
    change (x.r 1 + 9) % W64 = data i + 9
    rw [ptr, Nat.mod_eq_of_lt (by unfold data W64; omega : data i + 9 < W64)]
  · change Write q ((x.r RSP + 40) % W64) ∧ (x.r RSP + 40) % W64 ≠ 0x11af88 ∧
      (x.r RSP + 40) % W64 ≠ 0x11afb0
    rw [sp]
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), by decide, by decide⟩
  · change (x.r RSP + 39) % W64 = 0x11afb7
    rw [sp]; rfl
  · change Write q ((x.r RSP + 24) % W64) ∧ (x.r RSP + 24) % W64 ≠ 0x11af88 ∧
      (x.r RSP + 24) % W64 ≠ 0x11afb0
    rw [sp]
    exact ⟨Or.inr (Or.inl rfl), by decide, by decide⟩
  · exact ⟨sp, rfl⟩

#print axioms suffix

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
