import FormLang.Architecture.ServiceResidentTransferDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

theorem keep {i q} {x : XSt} {op fall} (h : Permit i q x op) (a : Nat)
    (away : ¬ Write q a) : (op.exec x fall).m.mem a = x.m.mem a := by
  cases op <;> try rfl
  case store64 addr _ =>
    have ne : a ≠ addr.eval x := fun e => away (e.symm ▸ h.1)
    simp [Op.exec, X86.upd, ne]
  case store8 addr _ =>
    change addr.eval x = 0x11afb7 at h
    have ne : a ≠ cell (addr.eval x) := by
      rw [h]
      exact fun e => away (.inr (.inr (.inl e)))
    simp [Op.exec, X86.upd, ne]
  case call target =>
    have ne : a ≠ x.r RSP - 8 := by
      rw [h.1]
      exact fun e => away (.inl e)
    simp [Op.exec, X86.upd, ne]

theorem Path.keep {i q p x t y n} (h : Path i q p x t y n) (a : Nat)
    (away : ¬ Write q a) : y.m.mem a = x.m.mem a := by
  induction h with
  | done => rfl
  | step _ _ permit _ ih => exact ih.trans (Transfer.keep permit a away)

#print axioms keep
#print axioms Path.keep

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
