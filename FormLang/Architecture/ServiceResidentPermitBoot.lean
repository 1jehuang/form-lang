import FormLang.Architecture.ServiceResidentPermitSubmission

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)
/-- Recover the enrollment operand on the observed relay CPU. The device
schedule is not required to end immediately after the last CALL. -/
theorem boot {ram cpu plan x inputs st d j h b bs t u n p lo hi ie irq q v replies}
    (startup : Startup.Run ram cpu plan x)
    (a : Packet.Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (actual : Relay.execute x ie st d irq q = some (.active v,replies))
    (stop : Relay.Terminal (.active v)) : v.r15 = h.enabled := by
  have path := a.gate.relay
  have en := (path.enabled ie irq).mp ⟨_,_,_,actual,stop⟩
  obtain ⟨s,k,y,w,cont,_,load,_,go⟩ := Relay.paid startup path.toDelivery irq en
  have ticks := ((go ie).1.first q).mp ⟨_,_,actual,stop⟩
  have same := (Prod.mk.inj (Option.some.inj (actual.symm.trans ((go ie).2 q ticks).1))).1
  injection same with eq
  have live : v.r15 = w.r15 := by rw [eq]; rfl
  exact live.trans ((submitted load.path.path).trans
    (cont.selected.r15.trans path.search.check.live.installed.mask))

#print axioms boot

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
