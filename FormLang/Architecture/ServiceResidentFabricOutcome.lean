import FormLang.Architecture.ServiceResidentFabricClear
import FormLang.Architecture.ServiceResidentFabricRefusal
import FormLang.Architecture.ServiceResidentFabricRet
import FormLang.Architecture.ServiceResidentFabricCompare
import FormLang.Architecture.ServiceResidentFabricLimit

namespace FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
open Backend.X64
open ServicePilotWirePoll (Status)
open ServiceResidentWipe ServiceResidentBus
open BootByteWalk (Bytes)
open Nonce.Shared (backing fill blend)

open ServicePilotLiveDecode (bytes)

/-- The callee in the returned cut still contains the updated exterior and
marked tables. Its wipe log, not its backing, is the current RAM. -/
structure Refusal (x : XSt) (q : List Pulse) (u : State) : Prop where
  callee : ∃ w, u.cleaned x = some (w,Scrub.final resident w.r false) ∧
    ServiceResident.Callee x w ∧ ServiceResidentBus.Certified w 0x1003da false 20523 ∧
    (Scrub.final resident w.r false).out = some (0xf4,0x11) ∧
    memory u = wipe resident (bytes w)
  exterior : memory u = wipe resident (Nonce.Shared.traffic x q).1
  clear : Cleared (memory u)

variable {ram cpu plan x ie st d q u rs v j ops tag}

theorem refused {n} (boot : Startup.Run ram cpu plan x)
    (c : Cut ram x ie st d q u rs v) (done : Done u) (a : Failure x st d j ops tag n v) :
    Refusal x q u := by
  obtain ⟨w,h,cl,map⟩ := a.wipe
  let m := (Nonce.Shared.traffic x q).1
  let z := backing m w
  have r : u.cleaned x = some (z,Scrub.final resident z.r false) := by
    rw [c.state,cleaned_install,h]; rfl
  have cert := certified map (traffic_ready boot q)
  have exec := cert.steps ie
  have wipe := c.cleared done ⟨_,_,r⟩
  refine ⟨⟨z,r,saved cl m,cert,exec.output.2.1,?_⟩,wipe.1,wipe.2⟩
  obtain ⟨src,log⟩ := cleaned_source r
  rw [memory,src,log]
  exact exec.cleared.1

/-- Exact reference state, even if the device schedule ends in a walk. -/
theorem Cut.last {n t} (c : Cut ram x ie st d q u rs v) (done : Done u)
    (a : Timeline x ie st d n t) : ticks q = n ∧ v = t := by
  have eq := (a.exact _).mp ⟨v,c.path,(effect _ _).1.mp (c.state ▸ done)⟩
  have path := c.path
  rw [eq,a.actual] at path
  exact ⟨eq,(Option.some.inj path).symm⟩

#print axioms refused
#print axioms Cut.last

end FormLang.Architecture.ServiceResidentWitnessElf.Enroll.Fabric
