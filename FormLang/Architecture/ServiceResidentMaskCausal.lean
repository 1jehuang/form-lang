import FormLang.Architecture.ServiceResidentMaskCycle
import FormLang.Architecture.ServiceResidentMaskCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Mask
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

private theorem replayTrail {st d n s t} (p : Trail st d n s t) (alt data : Status)
    (a : ∀ q, s.reads ≤ q → q < t.reads → alt q = st q)
    (b : ∀ q, s.rx ≤ q → q < t.rx → data q = d q) : Trail alt data n s t := by
  induction n generalizing s with
  | zero => exact p
  | succ n ih =>
    obtain ⟨ok,u,h,r⟩ := p
    have one : Trail st d 1 s u := ⟨ok,u,h,rfl⟩
    obtain ⟨x,y,_,replay⟩ := run_effect one.run
    obtain ⟨i,j,_,_⟩ := run_effect (Trail.run r)
    have e := replay alt data (fun q l k => a q l (Nat.lt_of_lt_of_le k i))
      (fun q l k => b q l (Nat.lt_of_lt_of_le k j))
    refine ⟨ok,u,?_,ih r (fun q l => a q (Nat.le_trans x l)) (fun q l => b q (Nat.le_trans y l))⟩
    rw [run] at e
    cases hs : step alt data s <;> rw [hs] at e
    · contradiction
    · exact e

private theorem wakeFields {f s t} (h : wakeAt f s = some t) :
    t.reads = s.reads ∧ t.rx = s.rx ∧ t.sent = s.sent := by
  simp only [wakeAt, resume, Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨irq,_,i,_,pair,_,_,_,e⟩ := h
  change some _ = some t at e
  cases Option.some.inj e
  exact ⟨rfl,rfl,rfl⟩

theorem Path.effect {st d f n s t} (p : Path st d f n s t) :
    s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧ t.sent = s.sent ∧
    ∀ (alt data : Status) (g : Supply),
      (∀ q, s.reads ≤ q → q < t.reads → alt q = st q) →
      (∀ q, s.rx ≤ q → q < t.rx → data q = d q) →
      (∀ q, s.reads-1 ≤ q → q < t.reads → g q = f q) → Path alt data g n s t := by
  induction p with
  | cpu h =>
    obtain ⟨a,b,c,_⟩ := run_effect h.run
    exact ⟨a,b,c,fun alt data _ x y _ => .cpu (replayTrail h alt data x y)⟩
  | @irq s t pc sp pos mode mem offer wake =>
    obtain ⟨a,b,c⟩ := wakeFields wake
    refine ⟨Nat.le_of_eq a.symm,Nat.le_of_eq b.symm,c,fun alt data g _ _ agree => ?_⟩
    have eq := agree (s.reads-1) (Nat.le_refl _) (by omega)
    apply Path.irq pc sp pos mode mem
    · unfold Offered
      rw [eq]
      exact offer
    · unfold wakeAt
      rw [eq]
      exact wake
  | join _ _ left right =>
    obtain ⟨a,b,c,l⟩ := left
    obtain ⟨x,y,z,r⟩ := right
    refine ⟨Nat.le_trans a x,Nat.le_trans b y,z.trans c,fun alt data g A B G => ?_⟩
    exact .join (l alt data g (fun q lo hi => A q lo (Nat.lt_of_lt_of_le hi x))
      (fun q lo hi => B q lo (Nat.lt_of_lt_of_le hi y))
      (fun q lo hi => G q lo (Nat.lt_of_lt_of_le hi x)))
      (r alt data g (fun q lo => A q (Nat.le_trans a lo))
        (fun q lo => B q (Nat.le_trans b lo))
        (fun q lo => G q (Nat.le_trans (Nat.sub_le_sub_right a 1) lo)))

#print axioms Path.effect

end FormLang.Architecture.ServiceResidentWitnessElf.Mask
