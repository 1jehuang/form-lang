import FormLang.Architecture.ServiceResidentGateCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Gate
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Sys.KReady.X64 (addr view)
open Sys.Kernel (CUR)

private theorem act_le (op : Op) (k : Nat) (s : S) (i : Nat) :
    (act op k s).cpu.m.mem i ≤ s.cpu.m.mem i := by
  cases op <;> try exact Nat.le_refl _
  change (if i = target s.cpu then 0 else s.cpu.m.mem i) ≤ s.cpu.m.mem i
  split
  · exact Nat.zero_le _
  · exact Nat.le_refl _

theorem Trail.le {n s t} (a : Trail n s t) (i : Nat) : t.cpu.m.mem i ≤ s.cpu.m.mem i := by
  induction n generalizing s with
  | zero => exact (show s = t from a) ▸ Nat.le_refl _
  | succ n ih =>
    obtain ⟨_, u, hu, tail⟩ := a
    refine Nat.le_trans (ih tail) ?_
    unfold step at hu
    split at hu
    · contradiction
    cases h : fetch s.cpu.m.mem s.pc with
    | none => rw [h] at hu; contradiction
    | some p =>
      obtain ⟨op, k⟩ := p
      rw [h] at hu
      cases Option.some.inj (show some (act op k s) = some u from hu)
      exact act_le op k s i

theorem Trail.unchanged {n s t k v} (a : Trail n s t) (eq : t.cpu.m.mem = s.cpu.m.mem)
    (pre : Gate.run k s = some v) (le : k ≤ n) : v.cpu.m.mem = s.cpu.m.mem := by
  obtain ⟨u, left, right⟩ := a.cut le
  cases Option.some.inj (left.run.symm.trans pre)
  funext i
  exact Nat.le_antisymm (left.le i) (eq ▸ right.le i)

#print axioms Trail.le
#print axioms Trail.unchanged

end FormLang.Architecture.ServiceResidentWitnessElf.Gate
