import FormLang.Architecture.ServiceResidentSubmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

/-- Memory keys outside the projected record cells, flag words and call slot. -/
def Away (a : Nat) :=
  (a < 0x11c100 ∨ 0x11d1f0 ≤ a ∨ a%8 ≠ 0) ∧
  (a < 0x600400 ∨ 0x600600 ≤ a ∨ a%32 ≠ 0) ∧ a ≠ 0x11af88

private theorem rowKeep (x : XSt) (p : Nat) (v : UInt8) (a : Nat) (ha : Away a)
    (hp : row p) : (store x p v).m.mem a = x.m.mem a := by
  apply ServiceResidentPacked.store_frame
  have h := ha.1
  unfold row at hp
  unfold cell
  omega

private theorem actKeep {s : S} (st d : Status) (op : Op) (w a : Nat) (ha : Away a)
    (hp : Permit s op) : (act st d op w s).base.m.mem a = s.base.m.mem a := by
  cases op <;> first | rfl | skip
  case call =>
    change s.sp = 0x11af90 at hp
    simp [act, hp, before, XSt.setM, X86.upd, ha.2.2]
  case flag =>
    have ne : a ≠ s.r10 := by
      have h := ha.2.1
      simp only [Permit] at hp
      omega
    simp [act, XSt.setM, X86.upd, ne]
  all_goals simp only [act]
  all_goals first | exact rowKeep _ _ _ _ ha hp | split <;> rfl

theorem Trail.keep {st d n s t} (h : Trail st d n s t) :
    ∀ a, Away a → t.base.m.mem a = s.base.m.mem a := by
  intro a ha
  induction n generalizing s with
  | zero => rw [show s = t from h]
  | succ n ih =>
    obtain ⟨ok,u,hu,r⟩ := h
    rw [ih r]
    unfold step at hu
    split at hu
    · contradiction
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at hu; contradiction
    | some pair =>
      obtain ⟨op,w⟩ := pair
      rw [hf] at hu
      change (if port s op then some (act st d op w s) else none) = some u at hu
      split at hu <;> cases hu
      exact actKeep st d op w a ha (ok.data hf)

theorem Trail.cut {st d n s t} (h : Trail st d n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Trail st d k s v ∧ Trail st d (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s,rfl,h⟩
  | succ k ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      obtain ⟨ok,u,hu,r⟩ := h
      obtain ⟨v,p,q⟩ := ih r (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v,⟨ok,u,hu,p⟩,q⟩

#print axioms Trail.keep
#print axioms Trail.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
