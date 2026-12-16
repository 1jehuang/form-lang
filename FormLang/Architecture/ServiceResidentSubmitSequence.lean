import FormLang.Architecture.ServiceResidentSubmitLimit
import FormLang.Architecture.ServiceResidentSubmitOpening

namespace FormLang.Architecture.ServiceResidentWitnessElf.Submit
open Backend.X64
open ServicePilotWirePoll (Status)
open Sys.KResident hiding store
open Enroll (S Core machine point)
open ServiceResidentPacked (store write base place)

open ServiceResidentWipe ServiceResidentBus
open Enroll.Fabric (overlay)
open ServiceResident.Grant (offered Verified)
open Traffic (Walk receive)
open Sys.KResident.Review (Book)

/-- Enter packet intake only at the nonempty-mask branch, retaining the exact
mixed controller state and ordered replies. The caller chooses the split. -/
def execute (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply) (q r : List Pulse) :
    Option (S × List Hardware.ServiceDma.Reply) := do
  let (.active s, rs) ← Done.Bus.execute x ie st d f q | none
  if s.pc = 0x11e4c0 then
    let (v, more) ← mixed st d r s
    return (v, rs ++ more)
  else none

theorem sequence {ram cpu plan x ie st d f n s q k t} (boot : Startup.Run ram cpu plan x)
    (a : Done.Bus.Limit x ie st d f n (.active s)) (time : ticks q = n)
    (pc : s.pc = 0x11e4c0) (w : Window st d k s t) (r : List Pulse) :
    execute x ie st d f q r =
      (run st d (ticks r) s).map (merge (Nonce.Shared.traffic x (q++r))) := by
  have branch : (overlay (Nonce.Shared.traffic x q).1 s).pc = 0x11e4c0 := pc
  unfold execute
  rw [a.finish q time]
  simp only [Done.Bus.merge, Done.Bus.install, Option.bind_eq_bind, Option.bind_some, branch, ite_true]
  rw [factor w.path w.endAt (Enroll.Fabric.traffic_ready boot q) r]
  unfold Nonce.Shared.traffic
  rw [events_append, ServiceResidentDma.run_append]
  cases run st d (ticks r) s <;> rfl

#print axioms sequence

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
