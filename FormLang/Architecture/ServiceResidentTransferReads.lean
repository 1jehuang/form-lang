import FormLang.Architecture.ServiceResidentTransferReplay

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

def Value (i : Nat) (q : Request) (x : XSt) (a : Nat) : Prop :=
  (a = data i + 9 ∧ Scrub.Low.byte x a = q.input.toNat) ∨
    ∃ k, ∃ hk : k < q.code.length, a = data i + 12 + k ∧ Scrub.Low.byte x a = q.code[k].toNat

theorem reads {i q x p y n} (a : Path i q 0x11e6cb x p y n) (h : Paid i q x)
    {b} (r : Read i q b) :
    Value i q y b ∧ (∀ j, i ≠ j → b < data j ∨ data j + 268 ≤ b) := by
  refine ⟨?_, (load r h.slot h.small).2.2.2⟩
  have same : Scrub.Low.byte y b = Scrub.Low.byte x b := by
    unfold Scrub.Low.byte
    rw [a.keep (cell b) (apart r)]
  have packet : x.r 1 = data i := h.packet
  rcases r with rfl | ⟨k, hk, rfl⟩
  · exact .inl ⟨rfl, same.trans (by rw [← packet]; exact h.arg)⟩
  · exact .inr ⟨k, hk, rfl, same.trans (by rw [← packet]; exact h.code k hk)⟩

theorem Allowed.read {i q s} (h : Allowed i q s) {rd addr fall}
    (f : fetch s.cpu.m.mem s.pc = some (.movzx rd addr,fall)) :
    Read i q (addr.eval s.cpu) := by
  obtain ⟨op, next, fetched, permit⟩ := h
  rw [f] at fetched
  cases fetched
  exact permit

#print axioms reads
#print axioms Allowed.read

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
