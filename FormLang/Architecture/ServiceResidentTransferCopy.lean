import FormLang.Architecture.ServiceResidentTransferPath
import FormLang.Architecture.ServiceResidentTransferLoop
import FormLang.Architecture.ServiceResidentTransferSuffix

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)
variable {i : Nat} {q : Request} {x c : XSt}

/-- After k complete iterations the same prefix that wrote the first k
words has justified every load and store. Recover its PC and registers from
the existing copy invariant by determinism, not from an independent input. -/
theorem copied (h : Paid i q x) (pos : q.code.length ≠ 0) (k : Nat) (le : k ≤ q.code.length) :
    ∃ y, Path i q 0x11e6cb x (if k = q.code.length then 0x11e6e8 else 0x11e6d2) y (3+5*k) ∧
      Copied q x y k ∧ y.r 0 = k := by
  induction k with
  | zero =>
    obtain ⟨pc,v,p⟩ := initial h
    rw [ite_eq_right pos] at p
    obtain ⟨y,t,a,b⟩ := ServiceResidentStage.prefix_run h pos 0 le
    obtain ⟨eq,rfl⟩ := unique p.trace t
    exact ⟨_,eq ▸ p,a,b⟩
  | succ k ih =>
    obtain ⟨v,p,inv,idx⟩ := ih (by omega)
    rw [ite_eq_right (by omega)] at p
    have ptr : v.r 1 = data i := (inv.regs 1 (by decide) (by decide)).trans h.packet
    obtain ⟨pc,u,next⟩ := iteration h.slot h.small ptr idx le
    have both := p.join next
    rw [show 3+5*k+5 = 3+5*(k+1) by omega] at both
    obtain ⟨y,t,a,b⟩ := ServiceResidentStage.prefix_run h pos (k+1) le
    obtain ⟨eq,rfl⟩ := unique both.trace t
    exact ⟨_,eq ▸ both,a,b⟩

private theorem contents (h : Paid i q x) :
    ∃ y, Path i q 0x11e6cb x 0x11e6e8 y (copyCost q.code.length) ∧ Copied q x y q.code.length := by
  by_cases empty : q.code.length = 0
  · obtain ⟨pc,v,p⟩ := initial h
    have price : (if q.code.length = 0 then 2 else 3) = copyCost q.code.length := by
      rw [empty]; rfl
    rw [price] at p
    obtain ⟨y,t,inv⟩ := ServiceResidentStage.copy h
    obtain ⟨eq,rfl⟩ := unique p.trace t
    exact ⟨_,eq ▸ p,inv⟩
  · obtain ⟨v,p,inv,_⟩ := copied h empty _ (Nat.le_refl _)
    rw [ite_eq_left rfl] at p
    rw [copyCost,ite_eq_right empty]
    exact ⟨_,p,inv⟩

/-- The certified CALL ends on the guest CPU used by this very handoff. -/
theorem certify (h : Paid i q x) (sp : x.r RSP = 0x11af90) (hand : Handoff q x c) :
    Path i q 0x11e6cb x 0x10040f c (ServiceResidentStage.cost q.code.length) := by
  obtain ⟨y,p,inv⟩ := contents h
  have ptr : y.r 1 = data i := (inv.regs 1 (by decide) (by decide)).trans h.packet
  have stack := (inv.regs RSP (by decide) (by decide)).trans sp
  obtain ⟨v,last⟩ := suffix (q := q) ptr h.slot stack
  have path := p.join last
  exact (unique path.trace hand.path).2 ▸ path

#print axioms copied
#print axioms certify

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
