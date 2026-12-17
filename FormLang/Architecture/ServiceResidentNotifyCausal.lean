import FormLang.Architecture.ServiceResidentNotifyRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Notify
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Done (attempted wrote Delivered price)
open Sys.KResident (putLE Entry)

private def Effect (st : Status) (s t : S) (replay : Status → Prop) : Prop :=
  t.base = s.base ∧ t.sp = s.sp ∧ t.rx = s.rx ∧ s.reads ≤ t.reads ∧
  (∃ xs, t.sent = s.sent ++ xs) ∧ ∀ alt : Status,
    (∀ q, s.reads ≤ q → q < t.reads → alt q = st q) → replay alt

private theorem stable (st : Status) (op : Op) (k : Nat) (s : S)
    (a : (act st op k s).base = s.base) (b : (act st op k s).sp = s.sp)
    (c : (act st op k s).rx = s.rx) (d : (act st op k s).reads = s.reads)
    (e : (act st op k s).sent = s.sent) (r : ∀ alt, act alt op k s = act st op k s) :
    Effect st s (act st op k s) (fun alt => act alt op k s = act st op k s) :=
  ⟨a,b,c,Nat.le_of_eq d.symm,⟨[],e.trans (List.append_nil _).symm⟩,fun alt _ => r alt⟩

private theorem actEffect (st : Status) (op : Op) (k : Nat) (s : S) :
    Effect st s (act st op k s) (fun alt => act alt op k s = act st op k s) := by
  cases op <;> try exact ⟨rfl,rfl,rfl,Nat.le_refl _,⟨[],(List.append_nil _).symm⟩,fun _ _ => rfl⟩
  rename_i i
  cases i
  case input =>
    refine ⟨rfl,rfl,rfl,Nat.le_succ _,⟨[],(List.append_nil _).symm⟩,?_⟩
    intro alt agree
    simp only [act, Done.act, agree s.reads (Nat.le_refl _) (Nat.lt_succ_self _)]
  case output => exact ⟨rfl,rfl,rfl,Nat.le_refl _,⟨[s.ax.toUInt8],rfl⟩,fun _ _ => rfl⟩
  case je | jne =>
    apply stable <;> simp only [act, Done.act] <;> first | exact fun _ => trivial | split <;> rfl
  case dec =>
    have frame (v : Nat) :
        let u := {s with pc := s.pc+k, di := v, zf := v == 0}
        Effect st s u (fun _ => u = u) :=
      ⟨rfl,rfl,rfl,Nat.le_refl _,⟨[],(List.append_nil _).symm⟩,fun _ _ => rfl⟩
    exact frame ((s.di+2^32-1)%2^32)
  all_goals apply stable <;> first | rfl | exact fun _ => rfl

private theorem stepEffect {st : Status} {s t : S} (h : step st s = some t) :
    Effect st s t (fun alt => step alt s = some t) := by
  unfold step at h
  split at h
  · contradiction
  next go =>
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at h; change none = some t at h; contradiction
    | some pair =>
      obtain ⟨op,k⟩ := pair
      rw [hf] at h
      change (if port s op then some (act st op k s) else none) = some t at h
      split at h
      · next hp =>
          cases h
          obtain ⟨a,b,c,d,e,r⟩ := actEffect st op k s
          refine ⟨a,b,c,d,e,?_⟩
          intro alt agree
          unfold step
          rw [ite_eq_right go,hf]
          change (if port s op then some (act alt op k s) else none) = _
          rw [ite_eq_left hp,r alt agree]
      · contradiction

/-- Replay preserves the exact trace endpoints and all access obligations. -/
theorem Trail.effect {st n s t} (h : Trail st n s t) :
    t.base = s.base ∧ t.sp = s.sp ∧ t.rx = s.rx ∧ s.reads ≤ t.reads ∧
    (∃ xs, t.sent = s.sent ++ xs) ∧ ∀ alt : Status,
      (∀ q, s.reads ≤ q → q < t.reads → alt q = st q) → Trail alt n s t := by
  induction n generalizing s with
  | zero =>
    cases (show s = t from h)
    exact ⟨rfl,rfl,rfl,Nat.le_refl _,⟨[],(List.append_nil _).symm⟩,fun _ _ => rfl⟩
  | succ n ih =>
    obtain ⟨ok,u,first,rest⟩ := h
    obtain ⟨a,b,c,d,⟨xs,hx⟩,r⟩ := stepEffect first
    obtain ⟨a',b',c',d',⟨ys,hy⟩,r'⟩ := ih rest
    refine ⟨a'.trans a,b'.trans b,c'.trans c,Nat.le_trans d d',
      ⟨xs ++ ys,by rw [hy,hx,List.append_assoc]⟩,?_⟩
    intro alt agree
    exact ⟨ok,u,r alt (fun q lo hi => agree q lo (Nat.lt_of_lt_of_le hi d')),
      r' alt (fun q lo hi => agree q (Nat.le_trans d lo) hi)⟩

#print axioms Trail.effect

end FormLang.Architecture.ServiceResidentWitnessElf.Notify
