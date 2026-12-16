import FormLang.Architecture.ServiceResidentDeclineMixed
import FormLang.Architecture.ServiceResidentDeclineErased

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

/-- Simultaneous device replay and exact cleanup prefix. The erasures are
measured on the *returned* byte map, not just its CPU-only projection. -/
structure Exposure (ram : BootByteWalk.Bytes) (x : XSt) (p : List Pulse)
    (t w : Done.State) (rs : List Hardware.ServiceDma.Reply) : Prop where
  state : w = Done.Bus.install (Nonce.Shared.traffic x p).1 t
  replies : rs = (Nonce.Shared.traffic x p).2
  exactRun : ServiceResidentDma.run resident (events p) (Done.Bus.memory t) = (Done.Bus.memory w,rs)
  ready : ServiceResidentPages.Ready resident (Done.Bus.memory w)
  frame : ∀ a, Written a → Done.Bus.memory w a = Done.Bus.memory t a
  separate : ServiceResidentDma.Separated (Done.Bus.memory w,rs)
    ((ServiceResidentDma.walks (events p)).foldl (ServiceResidentPages.advance resident)
      (Done.Bus.memory t))
    (Hardware.ServiceDma.run (ServiceResidentDma.requests (events p)) ram)
  order : (Done.Bus.erased w).reverse = (writes resident).take (Done.Bus.erased w).length
  bound : (Done.Bus.erased w).length ≤ 10243
  actual : Done.Bus.memory w = partialWipe resident (Done.Bus.source w) (Done.Bus.erased w).length

variable {ram cpu plan x h ie st d f s k u v t i}

theorem expose (a : Rejected ram x h st d s k u v) (boot : Startup.Run ram cpu plan x)
    (fx : Enroll.Fabric.Fixed x s) (path : Done.runAt x ie st d f i (Done.hand ie u) = some t)
    (p : List Pulse) : let z := Nonce.Shared.traffic x p
    Exposure ram x p t (Done.Bus.install z.1 t) z.2 := by
  have mid := (a.fixed fx).1
  obtain ⟨outside,eq,_⟩ := post_frame boot a.ret a.back.pc mid (a.endAt f).map path
  obtain ⟨run,ready,same,sep⟩ := post_observe boot outside eq p
  obtain ⟨order,le,mem⟩ := actual_erasure boot a.ret a.back.pc mid (a.endAt f).map path p
  exact ⟨rfl,rfl,run,ready,same,sep,order,le,mem⟩

#print axioms expose

end FormLang.Architecture.ServiceResidentWitnessElf.Submit
