import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- One declared byte and its staging cell, independent of the back edge. -/
theorem iteration {i : Nat} {q : Request} {x : XSt} {k : Nat} (b : i < 16)
    (small : q.code.length ≤ 256) (ptr : x.r 1 = data i) (idx : x.r 0 = k)
    (lt : k < q.code.length) : ∃ p y, Path i q 0x11e6d2 x p y 5 := by
  refine ⟨_, _, .step sites.read rfl ?_ (.step sites.write rfl ?_ (.step sites.inc rfl
    trivial (.step sites.cmp rfl trivial (.step sites.back rfl trivial .done))))⟩
  · refine Or.inr ⟨k, lt, ?_⟩
    rw [Addr.eval, ptr, idx, Nat.add_right_comm, Nat.mod_eq_of_lt (by unfold W64 data; omega)]
  · have dst : Addr.eval (Op.exec x 0x11e6d7 (.movzx 2 (.indexed 1 0 12)))
        (.scaled 0 0x11b900) = 0x11b900 + 8*k := by
      change (8*x.r 0 + 0x11b900) % W64 = _
      rw [idx, Nat.add_comm, Nat.mod_eq_of_lt (by unfold W64; omega)]
    rw [Permit, dst]
    exact ⟨.inr (.inr (.inr (.inr ⟨k, lt, by omega, rfl⟩))), by omega, by omega⟩

/-- The empty payload skips initialization. Neither path accesses RAM operands. -/
theorem initial {i q x} (h : Paid i q x) :
    ∃ p y, Path i q 0x11e6cb x p y (if q.code.length = 0 then 2 else 3) := by
  split
  · exact ⟨_, _, .step sites.test rfl trivial (.step sites.skip rfl trivial .done)⟩
  · rename_i pos
    refine ⟨_, _, .step sites.test rfl trivial (.step sites.skip ?_ trivial
      (.step sites.init rfl trivial .done))⟩
    have := h.small
    simp [Op.rip, Op.exec, h.test, Nat.mod_eq_of_lt (show q.code.length < 2^32 by omega), pos]

#print axioms iteration
#print axioms initial
end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
