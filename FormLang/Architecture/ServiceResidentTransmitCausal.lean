import FormLang.Architecture.ServiceResidentTransmitRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem actCausal (st : Status) (op : Op) (k : Nat) (s : S) :
    s.reads ≤ (act st op k s).reads ∧ (∃ tail, (act st op k s).sent = s.sent ++ tail) ∧
    ∀ st' : Status, (∀ i, s.reads ≤ i → i < (act st op k s).reads → st' i = st i) →
      act st' op k s = act st op k s := by
  cases op
  case input =>
    refine ⟨Nat.le_succ _, ⟨[], (List.append_nil _).symm⟩, ?_⟩
    intro st' agree
    simp only [act, agree s.reads (Nat.le_refl _) (Nat.lt_succ_self _)]
  case output => exact ⟨Nat.le_refl _, ⟨[s.ax.toUInt8], rfl⟩, fun _ _ => rfl⟩
  case je => cases hz : s.zf <;> simp [act,hz]
  case jne => cases hz : s.zf <;> simp [act,hz]
  all_goals
    obtain ⟨⟨base,cx,si,di,r8,sent⟩,pc,reads,ax,dx,zf⟩ := s
    exact ⟨Nat.le_refl reads, ⟨[], (List.append_nil sent).symm⟩, fun _ _ => rfl⟩

private theorem stepCausal {st s t} (h : step st s = some t) :
    s.reads ≤ t.reads ∧ (∃ tail, t.sent = s.sent ++ tail) ∧
    ∀ st' : Status, (∀ i, s.reads ≤ i → i < t.reads → st' i = st i) → step st' s = some t := by
  unfold step at *
  split at h
  · contradiction
  next hx =>
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at h; contradiction
    | some p =>
      obtain ⟨op,k⟩ := p
      rw [hf] at h
      change (if port s op then some (act st op k s) else none) = some t at h
      split at h
      · next hp =>
          cases h
          obtain ⟨a,b,c⟩ := actCausal st op k s
          refine ⟨a,b,fun st' agree => ?_⟩
          rw [ite_eq_right hx]
          change (if port s op then some (act st' op k s) else none) = _
          rw [ite_eq_left hp, c st' agree]
      · contradiction

theorem Trail.causal {st n s t} (h : Trail st n s t) :
    s.reads ≤ t.reads ∧ (∃ tail, t.sent = s.sent ++ tail) ∧
    ∀ st' : Status, (∀ i, s.reads ≤ i → i < t.reads → st' i = st i) → Trail st' n s t := by
  induction n generalizing s with
  | zero =>
    cases (show s = t from h)
    exact ⟨Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ _ => Eq.refl _⟩
  | succ n ih =>
    obtain ⟨ok,u,hu,rest⟩ := h
    obtain ⟨a,⟨x,hx⟩,p⟩ := stepCausal hu
    obtain ⟨b,⟨y,hy⟩,q⟩ := ih rest
    refine ⟨Nat.le_trans a b, ⟨x ++ y, by rw [hy,hx,List.append_assoc]⟩, ?_⟩
    intro st' agree
    exact ⟨ok,u,p st' (fun i lo hi => agree i lo (Nat.lt_of_lt_of_le hi b)),
      q st' (fun i lo hi => agree i (Nat.le_trans a lo) hi)⟩

#print axioms Trail.causal

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
