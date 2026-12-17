import FormLang.Architecture.ServiceResidentReclaimScan
import FormLang.Architecture.ServiceResidentReclaimDirt
import FormLang.Architecture.ServiceResidentReclaimLift
import FormLang.Architecture.ServiceResidentReclaimExact

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim

open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- A standalone dirty input to the fixed resident scan stops at refusal.
This does not assert that a guest can reach such an input. -/
theorem fault {x : XSt} {i : Nat} (t : Text x.m.mem) (st : Stack x)
    (hot : ServiceResidentReset.Readable x) (idx : x.r 9 = 0) (lt : i < 256)
    (ok : ∀ j, j < i → x.m.mem (address j) = 0) (bad : x.m.mem (address i) ≠ 0) :
    ∃ y, Path x (5*i+4) ⟨0x11e771,x⟩ ⟨0x11e450,y⟩ ∧ y.r 9 = i ∧
      y.m.mem = x.m.mem ∧ y.r 1 = x.r 14 % 2^32 ∧
      (∀ k v, drive k ⟨0x11e771,x⟩ = some v → v.pc ≠ 0x11ea01) := by
  obtain ⟨y, a, index, mem, out⟩ := dirty hot idx lt ok bad
  have p := (scan a t).path (x := x) st rfl (fun _ _ => rfl)
  refine ⟨y, p, index, mem, out, ?_⟩
  intro k v hv success
  have hk := (p.first (Or.inr rfl) k).2.1.mp ⟨v, hv, Or.inl success⟩
  subst k
  rw [p.drive] at hv
  cases Option.some.inj hv
  exact (by decide : (0x11e450 : Nat) ≠ 0x11ea01) success

#print axioms fault

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
