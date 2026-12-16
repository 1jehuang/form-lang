import FormLang.Architecture.ServiceResidentEnrollRun

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)

variable {st d : Status} {n : Nat} {s t : S}

theorem past (h : run st d n s = some t) (stop : stopped t.pc) (k : Nat)
    (gt : n < k) : run st d k s = none := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt gt
  rw [Nat.add_assoc, run_add, h]
  change run st d (j+1) t = none
  rw [run, show step st d t = none by unfold step; rw [ite_eq_left stop]]
  rfl

theorem «exact» (h : run st d n s = some t) (stop : stopped t.pc) (k : Nat) :
    (∃ u, run st d k s = some u ∧ stopped u.pc) ↔ k = n := by
  constructor
  · rintro ⟨u, hu, done⟩
    rcases Nat.lt_trichotomy k n with lt | eq | gt
    · rw [past hu done n lt] at h
      contradiction
    · exact eq
    · rw [past h stop k gt] at hu
      contradiction
  · rintro rfl
    exact ⟨t, h, stop⟩

private theorem act_effect (st d : Status) (op : Op) (w : Nat) (s : S) :
    let u := act st d op w s
    s.reads ≤ u.reads ∧ s.rx ≤ u.rx ∧ (∃ bs, u.sent = s.sent ++ bs) ∧
    ∀ alt data : Status,
      (∀ q, s.reads ≤ q → q < u.reads → alt q = st q) →
      (∀ q, s.rx ≤ q → q < u.rx → data q = d q) → act alt data op w s = u := by
  cases op
  case input =>
    simp only [act]
    split
    · refine ⟨Nat.le_succ _, Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun alt data a _ => ?_⟩
      rw [a s.reads (Nat.le_refl _) (Nat.lt_succ_self _)]
    · refine ⟨Nat.le_refl _, Nat.le_succ _, ⟨[], (List.append_nil _).symm⟩, fun alt data _ b => ?_⟩
      rw [b s.rx (Nat.le_refl _) (Nat.lt_succ_self _)]
  case output =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[s.ax.toUInt8], rfl⟩, fun _ _ _ _ => rfl⟩
  case je | jne | jae =>
    simp only [act]
    split <;> exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ _ _ _ => trivial⟩
  -- Abstract wrapping subtraction before projecting unchanged fields.
  case' reserve =>
    have h : ∃ v : Nat, ∀ a b, act a b .reserve w s = {s with pc := s.pc+w, sp := v, zf := v == 0} :=
      ⟨(s.sp+2^64-0x88)%2^64, fun _ _ => rfl⟩
    obtain ⟨v,h⟩ := h
    simp only [h]
  case' address8 =>
    have h : ∃ v : Nat, ∀ a b, act a b .address8 w s = {s with pc := s.pc+w, r8 := v} :=
      ⟨(s.r10+2^64-8)%2^64, fun _ _ => rfl⟩
    obtain ⟨v,h⟩ := h
    simp only [h]
  case reserve | address8 =>
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ _ _ _ => trivial⟩
  all_goals exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ _ _ _ => rfl⟩

theorem run_effect (h : run st d n s = some t) :
    s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧ (∃ bs, t.sent = s.sent ++ bs) ∧
    ∀ alt data : Status,
      (∀ q, s.reads ≤ q → q < t.reads → alt q = st q) →
      (∀ q, s.rx ≤ q → q < t.rx → data q = d q) → run alt data n s = some t := by
  induction n generalizing s with
  | zero =>
    rw [run, Option.some.injEq] at h
    subst t
    exact ⟨Nat.le_refl _, Nat.le_refl _, ⟨[], (List.append_nil _).symm⟩, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [run] at h
    unfold step at h
    split at h
    · contradiction
    next go =>
      cases hf : fetch s.base.m.mem s.pc with
      | none => rw [hf] at h; contradiction
      | some p =>
        obtain ⟨op,w⟩ := p
        rw [hf] at h
        change (if port s op then some (act st d op w s) else none).bind (run st d n) = some t at h
        split at h
        · rename_i ok
          obtain ⟨a,b,⟨bs,c⟩,replay⟩ := act_effect st d op w s
          obtain ⟨x,y,⟨cs,z⟩,tail⟩ := ih (s := act st d op w s) h
          refine ⟨Nat.le_trans a x, Nat.le_trans b y,
            ⟨bs ++ cs, by rw [z, c, List.append_assoc]⟩, fun alt data A B => ?_⟩
          apply fire hf rfl go ok
          rw [replay alt data (fun q l r => A q l (Nat.lt_of_lt_of_le r x))
            (fun q l r => B q l (Nat.lt_of_lt_of_le r y))]
          exact tail alt data (fun q l => A q (Nat.le_trans a l)) (fun q l => B q (Nat.le_trans b l))
        · contradiction

theorem «prefix» (h : run st d n s = some t) (stop : stopped t.pc) (k : Nat) (le : k ≤ n) :
    ∃ v, run st d k s = some v ∧ run st d (n-k) v = some t ∧
      (k < n → ¬ stopped v.pc) ∧ v.reads ≤ t.reads ∧ v.rx ≤ t.rx ∧
      (∃ bs cs, v.sent = s.sent ++ bs ∧ t.sent = v.sent ++ cs) ∧
      ∀ alt data : Status, (∀ q, s.reads ≤ q → q < v.reads → alt q = st q) →
        (∀ q, s.rx ≤ q → q < v.rx → data q = d q) → run alt data k s = some v := by
  have first := «exact» h stop k
  rw [← Nat.add_sub_of_le le, run_add] at h
  cases hv : run st d k s with
  | none => rw [hv] at h; contradiction
  | some v =>
    rw [hv] at h
    have rest : run st d (n-k) v = some t := h
    obtain ⟨a,b,⟨cs,z⟩,_⟩ := run_effect rest
    obtain ⟨_,_,⟨bs,c⟩,replay⟩ := run_effect hv
    exact ⟨v, rfl, rest, fun lt done => Nat.ne_of_lt lt (first.mp ⟨v,hv,done⟩),
      a, b, ⟨bs,cs,c,z⟩, replay⟩

#print axioms run_effect
#print axioms «exact»
#print axioms past
#print axioms «prefix»
end FormLang.Architecture.ServiceResidentWitnessElf.Enroll
