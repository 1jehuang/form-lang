import FormLang.Architecture.ServiceResidentRepeatDecision
import FormLang.Architecture.ServiceResidentRepeatDecide

namespace FormLang.Architecture.ServiceResidentWitnessElf.Repeat
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store play_history)
open Sys.KReady.Progress (Call Round Drain drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)

variable {ram origin f nonce i count bank v sel e last xs u w n t}
    (h : Decision ram origin f nonce i count bank v sel e last xs u w n t)
    (full : count = 2^64-1) (ie : Bool) (u' w' : Status) (irq : Mask.Supply)
    (k : Nat) (lt : k < 2)

include h full lt

theorem Decision.compare_cut :
    ∃ q, drive origin ie u' w' irq k (.issue (channels v) (Packet.entry sel)) =
      some (.issue (channels v) q) ∧ q.cpu.m.mem = sel.m.mem := by
  cases h with
  | ready _ low => omega
  | exhausted _ _ ov _ _ _ =>
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨Packet.entry sel,rfl,rfl⟩
    · obtain ⟨safe,q,step,next, _⟩ := ov.guard
      have one : Packet.Trail e.frame.owner 1 (Packet.entry sel) q := ⟨safe,q,step,rfl⟩
      have ne : q.pc ≠ 0x11e77c := Nat.ne_of_lt (Nat.lt_trans next.upper (by decide))
      have path := packet one origin ie u' w' irq (channels v)
      rw [show branch (channels v) q = .issue (channels v) q from ite_eq_right ne] at path
      exact ⟨q,path,one.frame.mem⟩

theorem Decision.fault_cut :
    ∃ q, drive origin ie u' w' irq (2+k) (.issue (channels v) (Packet.entry sel)) =
      some (.failed (.fault v.reads v.rx v.sent q)) ∧ q.cpu.m.mem = sel.m.mem := by
  cases h with
  | ready _ low => omega
  | exhausted _ _ ov recov _ _ =>
    have guard := packet ov.guard origin ie u' w' irq (channels v)
    unfold branch at guard
    simp only [Packet.entry, show (0x11e5ad : Nat) ≠ 0x11e77c by decide, ite_false, ite_true] at guard
    rw [drive_add, Packet.entry, guard, Option.bind_some]
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨⟨0x11e77c,last⟩,rfl,ov.memory⟩
    · have mov := Reclaim.fire (x := last)
        (Reclaim.at_11e77c (Reclaim.attached ov.armed.code)) (by decide) trivial
      obtain ⟨safe,q,step,_⟩ := recov.edge
      have one : Reclaim.Trail 1 ⟨0x11e77c,last⟩ q := ⟨safe,q,step,rfl⟩
      have eq := Option.some.inj (one.run.symm.trans mov.run)
      rw [eq] at one
      exact ⟨_,failed (Refusal.back one origin ie u' w' irq v.reads v.rx v.sent),ov.memory⟩

#print axioms Decision.compare_cut
#print axioms Decision.fault_cut

end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
