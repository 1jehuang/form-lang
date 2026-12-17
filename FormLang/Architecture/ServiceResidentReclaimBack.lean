import FormLang.Architecture.ServiceResidentReclaimFrame
import FormLang.Architecture.ServiceResidentReclaimFetch
import FormLang.Architecture.ServiceResidentReclaimBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

/-- The pending RET consumes one live step in the resident projection. -/
theorem back {x w} (pre : Ready x) (obj : Object x.m.mem) (r : AtRet x w) :
    Path x 1 ⟨0x100723,w⟩ ⟨0x11e72c,exec1 .ret w⟩ := by
  have b := boundary pre obj r.path
  have f := fetched (t := w) (b.pending .ret r.terminal).1
  rw [retPC] at f
  change bodyFetch ⟨0x100723,w⟩ = some (.ret,blen .ret) at f
  refine ⟨r.frame, .inr ⟨28,.ret,retPC.symm,b,r.terminal,fun _ => r⟩,
    ⟨0x11e72c,exec1 .ret w⟩,?_,rfl,r.frame⟩
  rw [advance, ite_eq_left (by change 0x1006c0 ≤ (0x100723 : Nat) ∧ 0x100723 < 0x100724; decide)]
  simp only [bodyStep, f, Option.bind_eq_bind, Option.bind_some, target,
    Guest.RetAccess.destination, r.slot, r.target]

#print axioms back

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
