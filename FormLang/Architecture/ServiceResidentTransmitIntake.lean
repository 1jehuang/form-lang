import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem actPorts (st d : Status) (op : Submit.Op) (w : Nat) (s : Enroll.S)
    : ((Submit.act st d op w s).bx, (Submit.act st d op w s).r12) = (s.bx, s.r12) := by
  cases op
  case je | jne | jae | ja | input => simp only [Submit.act]; split <;> rfl
  case dec =>
    have h : ∃ v : Nat, Submit.act st d .dec w s =
        {s with pc := s.pc+w, si := v, zf := v == 0, cf := s.si%2^32 == 0} :=
      ⟨(s.si+2^32-1)%2^32, rfl⟩
    obtain ⟨v,h⟩ := h
    rw [h]
  all_goals rfl

private theorem transfer {s t : Enroll.S} (p : Ports (Enroll.machine s))
    (eq : (t.bx,t.r12) = (s.bx,s.r12)) : Ports (Enroll.machine t) :=
  ⟨(congrArg Prod.fst eq).trans p.1, (congrArg Prod.snd eq).trans p.2⟩

open Submit in
theorem submitted {st d n s t} (p : Ports (Enroll.machine s)) (r : Submit.Trail st d n s t) :
    Ports (Enroll.machine t) := by
  induction n generalizing s with
  | zero => rw [← show s = t from r]; exact p
  | succ n ih =>
    obtain ⟨_,u,hu,rest⟩ := r
    apply ih _ rest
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
      exact transfer p (actPorts st d op w s)

/-- The original pre-dispatch cut retains both UART operands. -/
theorem opening {ram x h b st d s j y v} (a : Submit.Opening ram x h b st d s j)
    (l : Submit.Loaded ram x h b st d s j y v) : Ports (Enroll.machine y) :=
  submitted ⟨a.bx,a.data⟩ l.front

#print axioms submitted
#print axioms opening

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
