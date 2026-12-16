import FormLang.Architecture.ServiceResidentMaskFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem act_keep {st d : Status} {s : S} {op : Op} {w : Nat} (ok : Permit s op) :
    Keeps s.base (act st d op w s).base := by
  intro a away
  cases op <;> try rfl
  case call =>
    change s.sp = 0x11af90 at ok
    have ne : a ≠ (s.sp+2^64-8)%2^64 := by
      rw [ok]
      change a ≠ 0x11af88
      have := away.1
      omega
    simp only [act, XSt.setM, X86.upd, ite_eq_right ne]
  case store =>
    apply ServiceResidentPacked.store_frame
    rcases ok with h | h <;> rw [h] <;> exact away.2
  all_goals unfold act; dsimp only; split <;> rfl

theorem Trail.keep {st d n s t} (h : Trail st d n s t) : Keeps s.base t.base := by
  induction n generalizing s with
  | zero => rw [show s = t from h]; exact Keeps.self _
  | succ n ih =>
    obtain ⟨ok,v,hv,r⟩ := h
    refine Keeps.thenKeep ?_ (ih r)
    unfold step at hv
    split at hv
    · contradiction
    cases site : fetch s.base.m.mem s.pc with
    | none => rw [site] at hv; contradiction
    | some pair =>
      obtain ⟨op,w⟩ := pair
      rw [site] at hv
      change (if port s op then some (act st d op w s) else none) = some v at hv
      split at hv
      · cases hv
        exact act_keep (ok.data site)
      · contradiction

theorem Trail.cut {st d n s t} (h : Trail st d n s t) (k : Nat) (le : k ≤ n) :
    ∃ v, Trail st d k s v ∧ Trail st d (n-k) v t := by
  induction k generalizing n s with
  | zero => exact ⟨s, rfl, h⟩
  | succ k ih =>
    cases n with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ n =>
      obtain ⟨ok,u,hu,r⟩ := h
      obtain ⟨v,p,q⟩ := ih r (Nat.le_of_succ_le_succ le)
      rw [Nat.succ_sub_succ_eq_sub]
      exact ⟨v,⟨ok,u,hu,p⟩,q⟩

#print axioms Trail.keep
#print axioms Trail.cut

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
