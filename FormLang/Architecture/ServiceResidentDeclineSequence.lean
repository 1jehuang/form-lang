import FormLang.Architecture.ServiceResidentDeclineAbort
import FormLang.Architecture.ServiceResidentDeclineEvolve
import FormLang.Architecture.ServiceResidentSubmitFixed

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open Traffic (Walk Poll receive)
open ServiceResident.Raw (Follows Oversize)
open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)

/-- Use the returned intake state itself, including any page marks or DMA
updates. A split at a different instruction cannot enter this continuation. -/
def decline (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (q r l : List Pulse) :
    Option (Done.State × List Hardware.ServiceDma.Reply) := do
  let (u, rs) ← execute x ie st d f q r
  if u.pc = 0x11e450 then
    let (v, more) ← Done.Bus.run x ie st d f l (Done.hand ie u)
    return (v, rs ++ more)
  else none

variable {ram cpu plan x h ie st d f s k u v q r}

theorem Rejected.fixed (a : Rejected ram x h st d s k u v) (fx : Enroll.Fabric.Fixed x s) :
    Enroll.Fabric.Fixed x u ∧ Enroll.Fabric.Fixed x v := by
  have mid := a.path.path.fixed fx
  refine ⟨mid,fun i off => ?_⟩
  rw [a.mem]
  exact mid i off

theorem Rejected.project (a : Rejected ram x h st d s k u v)
    (boot : Startup.Run ram cpu plan x) (fx : Enroll.Fabric.Fixed x s)
    (seg : Segment ram x ie st d f q k s u) (time : ServiceResidentBus.ticks r = k) (l : List Pulse) :
    decline x ie st d f q r l = (Done.runAt x ie st d f (ServiceResidentBus.ticks l) (Done.hand ie u)).map
      (Done.Bus.merge (Nonce.Shared.traffic x (q++r++l))) := by
  have pc : (overlay (Nonce.Shared.traffic x (q++r)).1 u).pc = 0x11e450 := a.pc
  unfold decline
  rw [(seg.finish r time).1]
  simp only [merge, Option.bind_eq_bind, Option.bind_some, pc, ite_true]
  rw [Done.Bus.hand_install, post_factor boot a.ret a.back.pc (a.fixed fx).2
    (a.endAt f).map ie f (Enroll.Fabric.traffic_ready boot (q++r)) l]
  unfold Nonce.Shared.traffic
  rw [events_append (q++r) l, ServiceResidentDma.run_append]
  cases Done.runAt x ie st d f (ServiceResidentBus.ticks l) (Done.hand ie u) <;> rfl

#print axioms decline
#print axioms Rejected.fixed
#print axioms Rejected.project

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
