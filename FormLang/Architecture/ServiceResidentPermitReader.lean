import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

theorem receipt {ram f nonce st d j ops x e a v bank fs t n z}
    (p : Echo.Receipt ram f nonce st d j ops x e a v bank fs t n z) :
    (Echo.machine z).r 15 = v.r 15 := by
  change z.base.r 15 = _
  rw [p.ack.path.frame.2.1]
  exact congrFun p.sent.path.frame.2.1 15

private theorem act15 (st : Status) (op : Notify.Op) (k : Nat) (s : S) :
    (Notify.act st op k s).r15 = s.r15 := by
  obtain ⟨c,pc,i,r,ax,dx,zf,cf⟩ := s
  cases c
  cases op with
  | common i =>
    rw [Notify.act]
    cases i <;> rw [Done.act]
    all_goals split <;> rfl
  | _ => rfl

private theorem trail15 {st n s t} (h : Notify.Trail st n s t) : t.r15 = s.r15 := by
  induction n generalizing s with
  | zero => rw [show s = t from h]
  | succ n ih =>
    obtain ⟨_,u,hu,rest⟩ := h
    rw [ih rest]
    unfold Notify.step at hu
    split at hu
    · contradiction
    cases hf : Notify.fetch s.base.m.mem s.pc with
    | none => rw [hf] at hu; contradiction
    | some p =>
      obtain ⟨op,k⟩ := p
      rw [hf] at hu
      change (if Notify.port s op then some (Notify.act st op k s) else none) = some u at hu
      split at hu
      · cases hu
        exact act15 st op k s
      · contradiction

theorem next {origin y count u i r out k bs s}
    (w : Notify.Outcome origin y count u i r out k true bs s) : s.r15 = y.r 15 :=
  trail15 w.path

#print axioms receipt
#print axioms next
end FormLang.Architecture.ServiceResidentWitnessElf.Permit
