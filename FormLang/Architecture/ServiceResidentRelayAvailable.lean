import FormLang.Architecture.ServiceResidentRelayPaid
import FormLang.Architecture.ServiceResidentRelayMatch

namespace FormLang.Architecture.ServiceResidentWitnessElf.Relay
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open Enroll (S machine)
open Done (State)
open Done.Bus (install memory merge)
open Enroll.Fabric (overlay)

/-- In the fixed 64-bit resident projection, extending checked delivery to the
scheduler probe preserves the exact IRQ supply requirement. -/
theorem available {ram c plan x inputs st d j h b bs t u n p lo hi}
    (boot : Startup.Run ram c plan x)
    (a : Submit.Delivery ram x inputs st d j h b bs t u n p lo hi)
    (ie : Bool) (irq : Mask.Supply) :
    (∃ q z rs, execute x ie st d irq q = some (z,rs) ∧ Terminal z) ↔
      Mask.Enough irq p.reads (lo-p.reads-1) := by
  constructor
  · rintro ⟨q,z,rs,run,done⟩
    obtain ⟨v,seg⟩ := cut boot run
    obtain ⟨k,w,_,path,last⟩ := prior boot seg.path (seg.done.mp done)
    have lim := Done.Bus.limit boot (Done.finished path last)
    exact (a.search.available ie irq).mp ⟨_,(lim.first _).mpr (count k)⟩
  · intro enough
    obtain ⟨s,k,y,v,_,_,_,_,go⟩ := paid boot a irq enough
    exact ⟨_,((go ie).1.first _).mpr (count (Submit.elapsed h b p lo hi k))⟩

#print axioms available

end FormLang.Architecture.ServiceResidentWitnessElf.Relay
