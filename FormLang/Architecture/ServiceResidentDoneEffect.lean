import FormLang.Architecture.ServiceResidentDoneDrive
import FormLang.Architecture.ServiceResidentDoneCausal
import FormLang.Architecture.ServiceResidentMaskCausal
import FormLang.Architecture.ServiceResidentMaskWake

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done
open Backend.X64 Sys.KResident
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)

/-- Interrupt replay includes the preceding read because a mixed path may start at a wake. -/
theorem Flow.effect {st d f n s t} (p : Flow st d f n s t) :
    Mask.Keeps s.base t.base ∧ s.reads ≤ t.reads ∧ s.rx ≤ t.rx ∧
    (∃ xs, t.sent = s.sent ++ xs) ∧ ∀ (alt data : Status) (g : Mask.Supply),
      (∀ q, s.reads ≤ q → q < t.reads → alt q = st q) →
      (∀ q, s.rx ≤ q → q < t.rx → data q = d q) →
      (∀ q, s.reads-1 ≤ q → q < t.reads → g q = f q) → Flow alt data g n s t := by
  induction p with
  | cpu h =>
    obtain ⟨a,b,c,replay⟩ := h.effect
    exact ⟨h.keep,a,b,⟨[],c.trans (List.append_nil _).symm⟩,
      fun alt data g A B G => .cpu (replay alt data g A B G)⟩
  | tx h =>
    obtain ⟨base,_,rx,reads,sent,replay⟩ := h.effect
    exact ⟨by rw [base]; exact Mask.Keeps.self _,reads,Nat.le_of_eq rx.symm,sent,
      fun alt _ _ A _ _ => .tx (replay alt A)⟩
  | join _ _ left right =>
    obtain ⟨frame,a,b,⟨xs,hx⟩,l⟩ := left
    obtain ⟨frame',x,y,⟨ys,hy⟩,r⟩ := right
    refine ⟨frame.thenKeep frame',Nat.le_trans a x,Nat.le_trans b y,
      ⟨xs ++ ys,by rw [hy,hx,List.append_assoc]⟩,fun alt data g A B G => ?_⟩
    exact .join (l alt data g (fun q lo hi => A q lo (Nat.lt_of_lt_of_le hi x))
      (fun q lo hi => B q lo (Nat.lt_of_lt_of_le hi y))
      (fun q lo hi => G q lo (Nat.lt_of_lt_of_le hi x)))
      (r alt data g (fun q lo => A q (Nat.le_trans a lo))
        (fun q lo => B q (Nat.le_trans b lo))
        (fun q lo => G q (Nat.le_trans (Nat.sub_le_sub_right a 1) lo)))

#print axioms Flow.effect

end FormLang.Architecture.ServiceResidentWitnessElf.Done
