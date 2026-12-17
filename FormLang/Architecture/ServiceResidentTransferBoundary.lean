import FormLang.Architecture.ServiceResidentTransferReplay
import FormLang.Architecture.ServiceResidentTransferCopy

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

/-- The load sees the packed byte while its staging word is still untouched.
Only the following store writes that word in the resident projection. -/
theorem boundary {i q x} (h : Paid i q x) (text : Code x.m.mem) (k : Nat)
    (lt : k < q.code.length) :
    ∃ v u z, drive (3+5*k) (entry x) = some ⟨0x11e6d2,v⟩ ∧
      drive (4+5*k) (entry x) = some ⟨0x11e6d7,u⟩ ∧
      drive (5+5*k) (entry x) = some ⟨0x11e6df,z⟩ ∧ Copied q x v k ∧
      u.m.mem = v.m.mem ∧ u.r 2 = q.code[k].toNat ∧
      u.m.mem (0x11b900+8*k) = x.m.mem (0x11b900+8*k) ∧
      z.m.mem (0x11b900+8*k) = q.code[k].toNat ∧
      ∀ a, a ≠ 0x11b900+8*k → z.m.mem a = u.m.mem a := by
  obtain ⟨v,p,c,idx⟩ := copied h (by omega) k (Nat.le_of_lt lt)
  rw [ite_eq_right (Nat.ne_of_lt lt)] at p
  let u := Op.exec v 0x11e6d7 (.movzx 2 (.indexed 1 0 12))
  let z := Op.exec u 0x11e6df (.store64 (.scaled 0 0x11b900) 2)
  have start : drive (3+5*k) (entry x) = some ⟨0x11e6d2,v⟩ := (p.replay text).2
  have live := p.code text
  have before : drive (4+5*k) (entry x) = some ⟨0x11e6d7,u⟩ := by
    rw [show 4+5*k = 3+5*k+1 by omega, drive_add, start]
    change (step ⟨0x11e6d2,v⟩).bind (drive 0) = _
    simp only [step, (fetch_eq live _).trans sites.read]
    rfl
  have afterStore : drive (5+5*k) (entry x) = some ⟨0x11e6df,z⟩ := by
    rw [show 5+5*k = 4+5*k+1 by omega, drive_add, before]
    change (step ⟨0x11e6d7,u⟩).bind (drive 0) = _
    have code : Code u.m.mem := live
    simp only [step, (fetch_eq code _).trans sites.write]
    rfl
  obtain ⟨_,_,hi,_,dst,lo⟩ := h.bounds k lt
  have read : u.r 2 = q.code[k].toNat := by
    change Scrub.Low.byte v (Addr.eval v (.indexed 1 0 12)) = q.code[k].toNat
    rw [Addr.eval,c.regs 1 (by decide) (by decide),idx,Nat.add_right_comm,
      Nat.mod_eq_of_lt (Nat.lt_trans hi (show 0x11d1f0 < W64 by decide))]
    unfold Scrub.Low.byte
    rw [c.keep _ (.inr (Nat.le_trans (Nat.le_add_right _ 8) lo))]
    exact h.code k lt
  have write : z.m.mem = X86.upd u.m.mem (0x11b900+8*k) q.code[k].toNat := by
    change X86.upd u.m.mem ((8*v.r 0 + 0x11b900) % W64) (u.r 2 % W64) = _
    have := q.code[k].toNat_lt
    rw [idx,Nat.add_comm,Nat.mod_eq_of_lt (by unfold W64; omega),read,
      Nat.mod_eq_of_lt (by unfold W64; omega)]
  refine ⟨v,u,z,start,before,afterStore,c,rfl,read,c.keep _ (.inr (Nat.le_refl _)),?_,?_⟩
  · rw [write,X86.upd,ite_eq_left rfl]
  · intro a ne
    rw [write,X86.upd,ite_eq_right ne]

#print axioms boundary
end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
