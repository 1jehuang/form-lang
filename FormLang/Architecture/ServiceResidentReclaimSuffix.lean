import FormLang.Architecture.ServiceResidentReclaimFrame
import FormLang.Architecture.ServiceResidentReclaimFetch
import FormLang.Architecture.ServiceResidentReclaimStep

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)
open ServiceResidentReset (enter)
open Scrub (reset)
open ServicePlatformInitPC (rip)

/-- Use the executed prefix to justify the live fetch, translation and
operand footprint at the next instruction. The inductive tail itself
needs no independent hypothesis on RAM or permissions. -/
theorem follow {x : XSt} {p t q u k j} (pre : Ready x) (obj : Object x.m.mem)
    (head : XSteps reset 0 (enter x) p t j) (tail : XSteps reset p t q u k) :
    Path x k ⟨rip 0x1006c0 reset p,t⟩ ⟨rip 0x1006c0 reset q,u⟩ := by
  induction tail generalizing j with
  | refl => exact ⟨rfl,(boundary pre obj head).keep pre⟩
  | @step pc s i r q v n f go _ ih =>
    have b := boundary pre obj head
    have d := (b.pending i f).1
    refine ⟨b.keep pre, .inr ⟨pc,i,rfl,b,f,?_⟩,_,effect d go (fetched d),
      ih (head.trans (.one f go))⟩
    intro ret
    subst i
    cases go

/-- The backend proof stops immediately before the RET, not after it. -/
theorem body {x w} (pre : Ready x) (obj : Object x.m.mem) (r : AtRet x w) :
    Path x 2835 ⟨0x1006c0,enter x⟩ ⟨0x100723,w⟩ := by
  have p := follow pre obj .refl r.path
  rw [retPC] at p
  exact p

#print axioms follow
#print axioms body

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
