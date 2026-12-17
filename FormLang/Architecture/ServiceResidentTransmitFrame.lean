import FormLang.Architecture.ServiceResidentTransmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

theorem initial_machine (v : XSt) (i : Nat) (out : List UInt8) : machine (initial v i out) = v := by
  have hr : (machine (initial v i out)).m.reg = v.m.reg := by
    funext q
    dsimp only [machine]
    split <;> rfl
  dsimp only [machine] at hr ⊢
  rw [hr]
  rfl

private theorem act_frame (st : Status) (op : Op) (k : Nat) (s : S) :
    (act st op k s).base.m.mem = s.base.m.mem ∧ (act st op k s).base.m.reg = s.base.m.reg := by
  have ld (v : S) (a : Nat) : (load v a).base.m.mem = v.base.m.mem ∧
      (load v a).base.m.reg = v.base.m.reg := by
    constructor
    · simp only [load, touch]
    · simp only [load, touch]
  cases op
  case loadDI => exact ld {s with pc := s.pc+k} (Enroll.prev s.di)
  case loadSI => exact ld {s with pc := s.pc+k} (Enroll.prev s.si)
  case je | jne => dsimp only [act]; split <;> exact ⟨rfl,rfl⟩
  all_goals
    apply (fun {v : XSt} (h : v = s.base) => show v.m.mem = s.base.m.mem ∧ v.m.reg = s.base.m.reg from by rw [h]; exact ⟨rfl,rfl⟩)
    obtain ⟨⟨b,c,d,e,f,g⟩,pc,i,a,x,z⟩ := s
    exact Eq.refl b

private theorem base_frame {st n s t} (h : Trail st n s t) :
    t.base.m.mem = s.base.m.mem ∧ t.base.m.reg = s.base.m.reg := by
  induction n generalizing s with
  | zero => rw [show s = t from h]; exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨_,u,hu,rest⟩ := h
    obtain ⟨hm,hr⟩ := ih rest
    rw [hm,hr]
    unfold step at hu
    split at hu
    · contradiction
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at hu; contradiction
    | some p =>
      obtain ⟨op,k⟩ := p
      rw [hf] at hu
      change (if port s op then some (act st op k s) else none) = some u at hu
      split at hu
      · cases hu
        exact act_frame st op k s
      · contradiction

theorem Trail.frame {st n s t} (h : Trail st n s t) :
    t.base.m.mem = s.base.m.mem ∧ t.base.r = s.base.r ∧
    (machine t).m.mem = (machine s).m.mem ∧
    ∀ q, q ≠ 0 → q ≠ 1 → q ≠ 2 → q ≠ 6 → q ≠ 7 → q ≠ 8 →
      (machine t).r q = (machine s).r q := by
  obtain ⟨hm,hr⟩ := base_frame h
  refine ⟨hm,hr,hm,?_⟩
  intro q h0 h1 h2 h6 h7 h8
  dsimp only [XSt.r, machine]
  split <;> first | contradiction | exact congrFun hr q

#print axioms initial_machine
#print axioms Trail.frame

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
