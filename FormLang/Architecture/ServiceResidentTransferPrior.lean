import FormLang.Architecture.ServiceResidentTransferDrive
import FormLang.Architecture.ServiceResidentIssueExecution

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transfer
open Backend.X64 Sys.KService
open ServiceResidentStage (Op Addr Trace Paid Handoff Ready Copied sites cost copyCost)
open Gate (S)
open Packet (data Code)

variable {i n : Nat} {s t : S}

private theorem admissionStep (h : (0x11e550 ≤ s.pc ∧ s.pc < 0x11e63a) ∨ Issue.Inside s.pc) :
    advance s = Issue.advance s := by
  unfold Issue.Inside at h
  have live : ¬ exit s.pc := by unfold exit; omega
  have outside : ¬ (0x11e6cb ≤ s.pc ∧ s.pc < 0x11e713) := by omega
  rw [advance, ite_eq_right live, ite_eq_right outside]

private theorem guardPath (a : Gate.Trail n s t) : drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    have lt : s.pc < 0x11e63a := Nat.lt_trans safe.upper (by decide)
    rw [drive, admissionStep (.inl ⟨safe.lower,lt⟩), Issue.advance,ite_eq_left lt,Packet.advance,ite_eq_left safe.upper,q]
    exact ih p

private theorem packetPath (a : Packet.Trail i n s t) : drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    have lo : 0x11e550 ≤ s.pc := Nat.le_trans (by decide) safe.lower
    rw [drive, admissionStep (.inl ⟨lo,safe.upper⟩), Issue.advance,ite_eq_left safe.upper,Packet.advance,
      ite_eq_right (Nat.not_lt_of_le safe.lower),q]
    exact ih p

private theorem issuePath (a : Issue.Trail i n s t) : drive n s = some t := by
  induction n generalizing s with
  | zero => exact congrArg some (show s = t from a)
  | succ n ih =>
    obtain ⟨safe,v,q,p⟩ := a
    have loc := safe.inside
    unfold Issue.Inside at loc
    have ge : 0x11e63a ≤ s.pc := by omega
    rw [drive, admissionStep (.inr safe.inside), Issue.advance,ite_eq_right (Nat.not_lt_of_le ge),q]
    exact ih p

/-- In the fixed 64-bit resident projection, transfer agrees with admission
at every cut through the last debit or early exit, including that boundary. -/
theorem prior {x e y w z} (a : Issue.Execution x e y w) (g : Gate.Accepted z x e.frame.owner)
    (k : Nat) (le : k ≤ Issue.elapsed x e) : drive k (Gate.entry z) = Issue.drive k (Gate.entry z) := by
  rcases Nat.lt_or_ge k 17 with h | h
  · obtain ⟨_,p,_⟩ := g.path.cut (Nat.le_of_lt h)
    exact (guardPath p).trans (Issue.guard_drive p).symm
  have r := a.parsed
  rcases Nat.lt_or_ge k (17 + Packet.charge e.frame) with b | b
  · have bound : k-17 ≤ Packet.ticks x e.frame.owner := by rw [r.price]; omega
    obtain ⟨_,p,_⟩ := r.result.path.cut bound
    rw [← Nat.add_sub_of_le h, drive_add, Issue.drive_add, guardPath g.path, Issue.guard_drive g.path]
    exact (packetPath p).trans (Issue.packet_drive p).symm
  · unfold Issue.elapsed at le
    have bound : k-(17 + Packet.charge e.frame) ≤ Issue.ticks x e := by omega
    obtain ⟨_,p,_⟩ := a.path.cut bound
    have chain : drive (17 + Packet.charge e.frame) (Gate.entry z) = some (Issue.beginAt y e) := by
      rw [Issue.beginAt, ← r.price, ← r.dest, drive_add, guardPath g.path]
      exact packetPath r.result.path
    rw [← Nat.add_sub_of_le b, drive_add, Issue.drive_add, chain, Issue.chain r g]
    exact (issuePath p).trans p.drive.symm

#print axioms prior

end FormLang.Architecture.ServiceResidentWitnessElf.Transfer
