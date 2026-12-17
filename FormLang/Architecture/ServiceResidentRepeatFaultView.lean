import FormLang.Architecture.ServiceResidentRepeatView
import FormLang.Architecture.ServiceResidentRepeatEarly
import FormLang.Architecture.ServiceResidentRepeatReturn
import FormLang.Architecture.ServiceResidentRepeatScrub
import FormLang.Architecture.ServiceResidentRepeatBounds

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
private theorem live {st d s b} {k : Nat} (h : Mask.Trail st d k s b) (pos : 0 < k) :
    s.pc ≠ 0x1003da := by
  cases k with
  | zero => omega
  | succ k => have := h.1.lo; omega

theorem Decision.refusal {ram origin f nonce i count bank v sel e last xs u w n t}
    (h : Decision ram origin f nonce i count bank v sel e last xs u w n t)
    (full : count = 2^64-1) (ie : Bool) (irq : Mask.Supply) {k q}
    (run : drive origin ie u w irq k (.issue (channels v) (Packet.entry sel)) = some q)
    (le : k ≤ n) : ∃ y, view q = some ⟨v.reads,v.rx,v.sent,y⟩ ∧ y.m.mem = sel.m.mem ∧ cleanup (n-k) q := by
  have total := h.bounds.1.mpr full
  by_cases early : k < 2
  · obtain ⟨a,path,mem⟩ := h.compare_cut full ie u w irq k early
    rw [Option.some.inj (run.symm.trans path)]
    exact ⟨a.cpu,rfl,mem,trivial⟩
  by_cases fault : k < 4
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ k by omega)
    obtain ⟨a,path,mem⟩ := h.fault_cut full ie u w irq j (by omega)
    rw [Option.some.inj (run.symm.trans path)]
    exact ⟨a.cpu,rfl,mem,trivial⟩
  by_cases ret : k < 13
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 4 ≤ k by omega)
    cases h with
    | ready _ low => omega
    | exhausted _ _ ov recov _ _ =>
      obtain ⟨a,p,suffix,r,x,o,go⟩ := recov.return_at ie j (by omega)
      have ne := live suffix (by omega)
      simp only [Done.hand,ite_eq_right ne] at go
      rw [show 4+j = 2+(2+j) from Nat.add_assoc 2 2 j] at run
      have path := link (packet ov.guard origin ie u w irq (channels v)) (failed (go u w irq))
      rw [Option.some.inj (run.symm.trans path)]
      refine ⟨machine a,?_,(Refusal.return_mem ov.armed.code p (by omega)).trans ov.memory,trivial⟩
      simp only [view,Refusal.view,r,x,o]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 13 ≤ k by omega)
  obtain ⟨a,z,path,r,x,o,mem,_,_,cut⟩ := h.wipe_at full ie u w irq j (by omega)
  rw [Option.some.inj (run.symm.trans path)]
  refine ⟨machine a,?_,mem,⟨j,by omega,cut⟩⟩
  simp only [view,Refusal.view,r,x,o]

#print axioms Decision.refusal
end FormLang.Architecture.ServiceResidentWitnessElf.Repeat
