import FormLang.Architecture.ServiceResidentDoneChain
import FormLang.Architecture.ServiceResidentEnrollStable
import FormLang.Architecture.ServiceResidentDoneEffect

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

def reads : State → Nat
  | .before v => Enroll.reads v
  | .active s | .scrub s _ => s.reads

def cursor : State → Nat
  | .before v => Enroll.cursor v
  | .active s | .scrub s _ => s.rx

private theorem txAct (st : Status) (op : Op) (k : Nat) (s : S) :
    s.reads ≤ (act st op k s).reads ∧ s.rx ≤ (act st op k s).rx ∧ ∀ alt : Status,
      (∀ q, q < (act st op k s).reads → alt q = st q) → act alt op k s = act st op k s := by
  cases op
  case input =>
    refine ⟨Nat.le_succ _,Nat.le_refl _,fun alt A => ?_⟩
    simp only [act,A s.reads (Nat.lt_succ_self _)]
  case je | jne =>
    simp only [act]; split <;> exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => trivial⟩
  case dec =>
    have frame (v : Nat) :
        let u := {s with pc := s.pc+k, di := v, zf := v == 0}
        s.reads ≤ u.reads ∧ s.rx ≤ u.rx ∧ ∀ alt : Status,
          (∀ q, q < u.reads → alt q = st q) → u = u :=
      ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩
    exact frame ((s.di+2^32-1)%2^32)
  all_goals exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl⟩

private theorem txStable {st : Status} {s t : S} (h : step st s = some t) :
    s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧ ∀ alt : Status,
      (∀ q, q < t.reads → alt q = st q) → step alt s = some t := by
  unfold step at h ⊢
  split at h
  · contradiction
  next go =>
    simp only [ite_eq_right go]
    cases hf : fetch s.base.m.mem s.pc with
    | none => rw [hf] at h; contradiction
    | some pair =>
      obtain ⟨op,k⟩ := pair
      simp only [hf, Bind.bind, Option.bind] at h ⊢
      split at h
      · next hp =>
          cases h
          simp only [ite_eq_left hp]
          obtain ⟨a,b,r⟩ := txAct st op k s
          exact ⟨a,b,fun alt A => congrArg some (r alt A)⟩
      · contradiction

private theorem tickStable {st d f s t} (h : tick st d f s = some t) :
    s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < t.reads → alt q = st q) → (∀ q, q < t.rx → data q = d q) →
      (∀ q, q ≤ t.reads → g q = f q) → tick alt data g s = some t := by
  unfold tick at h ⊢
  split at h
  next site =>
    obtain ⟨a,b,r⟩ := txStable h
    exact ⟨a,b,fun alt _ _ A _ _ => by rw [ite_eq_left site,r alt A]⟩
  next off =>
    simp only [ite_eq_right off,Mask.advance] at h ⊢
    split at h
    next parked =>
      have counts : t.reads = s.reads ∧ t.rx = s.rx := by
        simp only [Mask.wakeAt, Mask.resume, Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨irq,_,i,_,pair,_,_,_,e⟩ := h
        change some _ = some t at e
        cases Option.some.inj e
        exact ⟨rfl,rfl⟩
      rw [counts.1,counts.2]
      refine ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ g _ _ G => ?_⟩
      rw [ite_eq_left parked,Mask.wakeAt,G _ (Nat.sub_le _ _)]
      exact h
    next moving =>
      have one (a b : Status) : Mask.run a b 1 s = Mask.step a b s := by
        rw [Mask.run]
        cases Mask.step a b s <;> rfl
      rw [← one] at h
      obtain ⟨a,b,_,r⟩ := Mask.run_effect h
      refine ⟨a,b,fun alt data _ A B _ => ?_⟩
      rw [ite_eq_right moving,← one]
      exact r alt data (fun q _ => A q) (fun q _ => B q)

private theorem stableStep {x ie st d f s t} (p : stepAt x ie st d f s = some t) :
    reads s ≤ reads t ∧ cursor s ≤ cursor t ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < reads t → alt q = st q) → (∀ q, q < cursor t → data q = d q) →
      (∀ q, q ≤ reads t → g q = f q) → stepAt x ie alt data g s = some t := by
  cases s with
  | before u =>
    rw [stepAt, Option.map_eq_some_iff] at p
    obtain ⟨v,h,rfl⟩ := p
    have one (a b : Status) : Enroll.runAt x ie a b 1 u = Enroll.stepAt x ie a b u := by
      rw [Enroll.runAt]
      cases Enroll.stepAt x ie a b u <;> rfl
    rw [← one] at h
    obtain ⟨l,r,replay⟩ := Enroll.stable h
    have counts : reads (arrive v) = Enroll.reads v ∧ cursor (arrive v) = Enroll.cursor v := by
      cases v with
      | header => rw [arrive]; split <;> exact ⟨rfl,rfl⟩
      | _ => exact ⟨rfl,rfl⟩
    rw [counts.1,counts.2]
    refine ⟨l,r,fun alt data _ A B _ => ?_⟩
    rw [stepAt,← one,replay alt data A B]
    rfl
  | active u =>
    rw [stepAt, Option.map_eq_some_iff] at p
    obtain ⟨v,h,rfl⟩ := p
    obtain ⟨l,r,replay⟩ := tickStable h
    have counts : reads (hand ie v) = v.reads ∧ cursor (hand ie v) = v.rx := by
      unfold hand
      split <;> exact ⟨rfl,rfl⟩
    rw [counts.1,counts.2]
    refine ⟨l,r,fun alt data g A B G => ?_⟩
    rw [stepAt,replay alt data g A B G]
    rfl
  | scrub u w =>
    rw [stepAt, Option.map_eq_some_iff] at p
    obtain ⟨v,h,rfl⟩ := p
    refine ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ _ _ => ?_⟩
    rw [stepAt,h]
    rfl

/-- An arbitrary parked start can wake at zero reads, where `reads - 1`
saturates to zero. Interrupt agreement therefore includes that index. -/
theorem stable {x ie st d f n s t} (p : runAt x ie st d f n s = some t) :
    reads s ≤ reads t ∧ cursor s ≤ cursor t ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, q < reads t → alt q = st q) → (∀ q, q < cursor t → data q = d q) →
      (∀ q, q ≤ reads t → g q = f q) → runAt x ie alt data g n s = some t := by
  induction n generalizing s with
  | zero =>
    rw [runAt] at p
    cases p
    exact ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ _ _ _ _ => rfl⟩
  | succ n ih =>
    rw [runAt] at p
    cases e : stepAt x ie st d f s with
    | none => rw [e] at p; contradiction
    | some u =>
      rw [e] at p
      obtain ⟨a,b,first⟩ := stableStep e
      obtain ⟨c,k,rest⟩ := ih (s := u) p
      refine ⟨Nat.le_trans a c,Nat.le_trans b k,fun alt data g A B G => ?_⟩
      rw [runAt,first alt data g (fun q l => A q (Nat.lt_of_lt_of_le l c))
        (fun q l => B q (Nat.lt_of_lt_of_le l k)) (fun q l => G q (Nat.le_trans l c))]
      exact rest alt data g A B G

#print axioms stable
end FormLang.Architecture.ServiceResidentWitnessElf.Done
