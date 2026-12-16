import FormLang.Architecture.ServiceResidentFabricReached
import FormLang.Architecture.ServiceResidentFabricMemory
import FormLang.Architecture.ServiceResidentFrontExterior

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

/-- Frame at a cut of the fixed 64-bit resident projection. -/
structure View (ram : Bytes) (x : XSt) (ie : Bool) (st d : Status) (v : State) : Prop where
  path : Reached x ie st d v
  fixed : ∀ a, ¬Written a → memory v a = Prime.image x.m.mem a
  outer : Hardware.ServiceDma.AgreeOutside ServiceResidentDma.reserved (memory v) ram
  ready : ServiceResidentPages.Ready resident (memory v)

theorem view {ram cpu plan x ie st d n v} (boot : Startup.Run ram cpu plan x)
    (path : launch x ie st d n = some v) : View ram x ie st d v := by
  have a := reached boot path
  have fixed := a.fixed boot
  have frame := Nonce.original_frame boot fixed
  exact ⟨a, fixed, frame.1, frame.2⟩

theorem View.access {ram x ie st d s} (a : View ram x ie st d (.header s)) :
    s.pc = 0x11e428 ∨ Access s := by
  cases a.path with
  | header back _ rest => exact rest.access back

#print axioms view
#print axioms View.access

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
