import FormLang.Architecture.ServiceResidentReusePath

namespace FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
open Backend.X64 (XSt)
open ServiceResidentWitnessElf
open Sys.KResident Sys.KResident.Review
open Sys.KResident.Rate (Snapshot Record)
open ServiceResidentBus (Pulse ticks events)
open Hardware.ServiceDma (Reply)
open ServiceResidentDma (Event)
open ServicePilotLiveDecode (bytes)

/-- Each realized step, including a lost reservation, replays at its actual cut. -/
theorem Path.replay_eq {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es) :
    replay p a ps = some z := by
  induction r with
  | nil => rfl
  | @boot i a b v ram mid ps _ _ _ _ _ _ first _ ih =>
    refine (Restart.split (xs := [.boot v]) (ys := ps)).mpr ⟨b, ?_, ih⟩
    simp [replay, advance, first.valid]
  | @gap i a b g ram ps _ _ _ _ ok _ ih =>
    refine (Restart.split (xs := [.gap g]) (ys := ps)).mpr ⟨b, ?_, ih⟩
    simp [replay, advance, ok]

/-- Only boots consume commissioned plans. Gaps preserve the current index. -/
theorem Path.shift {p env i a ram ps z m rs es} (r : Path p env i a ram ps z m rs es)
    {env2 : Nat → Plan} {j : Nat} (same : ∀ k, k < count ps → env (i+k) = env2 (j+k)) :
    Path p env2 j a ram ps z m rs es := by
  induction r generalizing j with
  | nil => exact .nil _ _ _
  | gap ok _ ih => exact .gap ok (ih same)
  | boot first _ ih =>
    rw [count] at same
    have head := same 0 (Nat.zero_lt_succ _)
    simp only [Nat.add_zero] at head
    rw [head] at first
    refine .boot first (ih ?_)
    intro k hk
    simpa only [Nat.add_assoc, Nat.add_comm 1 k] using same (k+1) (Nat.succ_lt_succ hk)

#print axioms Path.replay_eq
#print axioms Path.shift

end FormLang.Architecture.ServiceResident.Grant.Restart.Reuse
