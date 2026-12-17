import FormLang.Architecture.ServiceResidentEchoRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Echo
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

private theorem actStable (st d : Status) (op : Op) (k : Nat) (s : S) (h : op ≠ .input) :
    (act st d op k s).reads = s.reads ∧ (act st d op k s).rx = s.rx ∧
    ∀ a b, act a b op k s = act st d op k s := by
  cases op with
  | input => contradiction
  | je | jne => cases e : s.zf <;> simp [act,e]
  | storeDI | storeBP | call | down =>
    constructor
    · rw [act]
    constructor
    · rw [act]
    intro a b
    rfl
  | _ => exact ⟨rfl,rfl,fun _ _ => rfl⟩

private theorem stepCausal {st d s u} (h : step st d s = some u) :
    s.reads ≤ u.reads ∧ s.rx ≤ u.rx ∧ u.reads + u.rx ≤ s.reads + s.rx + 1 ∧
    ∀ a b : Status, (s.reads < u.reads → a s.reads = st s.reads) →
      (s.rx < u.rx → b s.rx = d s.rx) → step a b s = some u := by
  unfold step at *
  split at h <;> rename_i ex
  · contradiction
  simp only [ite_eq_right ex]
  cases e : fetch s.base.m.mem s.pc with
  | none => rw [e] at h; contradiction
  | some p =>
    obtain ⟨op,k⟩ := p
    rw [e] at h
    cases ep : port s op <;> simp [ep] at h ⊢
    subst u
    by_cases hi : op = .input
    · subst op
      by_cases hp : (s.dx % 65536 == 0x3fd) = true
      · simp [act,readPort,hp,Nat.add_right_comm]
        intro a ha
        rw [ha]
      · simp [act,readPort,hp,Nat.add_assoc]
        intro a hb
        rw [hb]
    · obtain ⟨r,x,replay⟩ := actStable st d op k s hi
      exact ⟨by omega,by omega,by rw [r,x]; omega,fun a b _ _ => replay a b⟩

theorem Trail.causal {st d n s t} (h : Trail st d n s t) :
    s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧ t.reads + t.rx ≤ s.reads + s.rx + n ∧
    ∀ (st' d' : Status), (∀ i, s.reads ≤ i → i < t.reads → st' i = st i) →
      (∀ r, s.rx ≤ r → r < t.rx → d' r = d r) → Trail st' d' n s t := by
  induction n generalizing s with
  | zero => rw [show s = t from h]; exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ok,u,hu,rest⟩ := h
    obtain ⟨a,b,c,one⟩ := stepCausal hu
    obtain ⟨x,y,z,many⟩ := ih rest
    refine ⟨Nat.le_trans a x,Nat.le_trans b y,by omega,?_⟩
    intro p q hp hq
    exact ⟨ok,u,one p q (fun l => hp _ (Nat.le_refl _) (Nat.lt_of_lt_of_le l x))
      (fun l => hq _ (Nat.le_refl _) (Nat.lt_of_lt_of_le l y)),
      many p q (fun i l => hp i (Nat.le_trans a l)) (fun i l => hq i (Nat.le_trans b l))⟩

#print axioms Trail.causal

end FormLang.Architecture.ServiceResidentWitnessElf.Echo
