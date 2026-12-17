import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

private theorem actR15 (st d : Status) (op : Submit.Op) (w : Nat) (s : S) :
    (Submit.act st d op w s).r15 = s.r15 := by
  cases op
  case je | jne | jae | ja | input => simp only [Submit.act]; split <;> rfl
  case dec =>
    have h : ∃ v : Nat, Submit.act st d .dec w s =
        {s with pc := s.pc+w, si := v, zf := v == 0, cf := s.si%2^32 == 0} :=
      ⟨(s.si+2^32-1)%2^32, rfl⟩
    obtain ⟨v,h⟩ := h
    rw [h]
  all_goals rfl

open Submit in
theorem submitted {st d n s t} (r : Submit.Trail st d n s t) : t.r15 = s.r15 := by
  induction n generalizing s with
  | zero => rw [show s = t from r]
  | succ n ih =>
    obtain ⟨_,u,hu,rest⟩ := r
    rw [ih rest]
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
      exact actR15 st d op w s

#print axioms submitted

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
