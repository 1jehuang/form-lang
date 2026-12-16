import FormLang.Architecture.ServiceResidentInterleaveReached
import FormLang.Architecture.ServiceResidentInterleaveMemory

namespace FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)
open Enroll (S Core machine point)
open Enroll.Fabric (overlay)

/-- Evidence on the uninterrupted CPU at this cut. The exterior frame and
byte-table interpretation are inherited, not assumed at each event. -/
structure View (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply)
    (v : State) : Prop where
  path : Reached x ie st d f v
  fixed : ∀ a, ¬Written a → memory v a = Prime.image x.m.mem a
  outer : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved (memory v) ram
  ready : ServiceResidentPages.Ready resident (memory v)
  erasure : (erased v).reverse = (writes resident).take (erased v).length ∧
    (erased v).length ≤ 10243 ∧ memory v = partialWipe resident (source v) (erased v).length

theorem view {ram cpu plan x ie st d f n v} (boot : Startup.Run ram cpu plan x)
    (p : launch x ie st d f n = some v) : View ram x ie st d f v := by
  have a := reached boot p
  have keep := a.fixed boot
  have frame := Nonce.original_frame boot keep
  exact ⟨a,keep,frame.1,frame.2,a.erasure boot⟩

/-- Full mixed-state equality and the actual post-walk bytes at the same
CPU prefix. The device list may include rejected requests and failed walks. -/
structure Cut (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (f : Mask.Supply)
    (q : List Pulse) (u : State) (rs : List Hardware.ServiceDma.Reply) (v : State) : Prop where
  path : launch x ie st d f (ticks q) = some v
  frame : View ram x ie st d f v
  state : u = install (Nonce.Shared.traffic x q).1 v
  exact : ServiceResidentDma.run resident (events q) (memory v) = (memory u,rs)

#print axioms view
#print axioms Cut

end FormLang.Architecture.ServiceResidentWitnessElf.Done.Bus
