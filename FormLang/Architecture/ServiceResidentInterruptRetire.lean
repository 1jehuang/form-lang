import FormLang.Architecture.ServiceResidentFence

namespace FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
open Backend.X64
open Sys.KService (Request)
open BootByteWalk (Bytes)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside)

variable {ram : Bytes} {q : Request} {x out : XSt} {dev : Device} {n : Nat}

/-- The actual return before reset agrees with the reported result outside reserved RAM. -/
theorem retired {e a result} (g : Resume.Jump ram dev x e a q out result n) :
    Outside a.result out := by
  obtain ⟨u, drive, frame⟩ := Fence.reset_at g 0 (by decide)
  cases Option.some.inj drive
  obtain ⟨_, _, inv⟩ := g.ran
  intro p off
  refine Eq.trans (inv.fills.off p ?_).symm (frame p off)
  unfold reserved at off
  intro t
  cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega

#print axioms retired

end FormLang.Architecture.ServiceResidentWitnessElf.Interrupt
