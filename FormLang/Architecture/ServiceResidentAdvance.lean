import FormLang.Architecture.ServiceResidentAdvanceAligned
import FormLang.Architecture.ServiceResidentAdvanceBounds
import FormLang.Architecture.ServiceResidentAdvanceMinimum
import FormLang.Architecture.ServiceResidentAdvanceObserve
import FormLang.Architecture.ServiceResidentAdvancePrefix
import FormLang.Architecture.ServiceResidentAdvanceRelease
import FormLang.Architecture.ServiceResidentAdvanceSharp

/-! Successor selection on the same issued rows as the TX/ACK receipts.
Per occurrence, the fixed 64-bit projection continues on the reached CPU:
through the next guard, up to NEXT, or through the failure wipe. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Index the series and agenda together with `Advance.visit`. A batch's
last successor is its miss, never the first hit of the following batch. -/
theorem Dispatch.successors {ram cpu plan x inputs st tail j h b bs}
    {t : Sys.KResident.Stream.Trace} {u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st (ServiceResident.Grant.offered t.input tail) j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (approved : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (actual : Relay.execute x ie st (ServiceResident.Grant.offered t.input tail) irq q = some (z,replies))
    (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots ns, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Refusal.Series ram x inputs h.nonce st (ServiceResident.Grant.offered t.input tail) j
        (Traffic.schedule h (b::bs)) t.entries xs slots ns ∧
      Advance.Agenda t.entries xs (Advance.upcoming rs) ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,r⟩ := a.issued actual stop
  obtain ⟨slots,order,sent,code,ports⟩ := Transmit.scheduled r boot actual stop served.picked
  obtain ⟨ns,receipts⟩ := Echo.scheduled r served.picked approved sent tail
  have saved := Refusal.boot boot a.packets actual stop served
  obtain ⟨_,_,_,_,_,pick,_⟩ := served.picked.first
  obtain ⟨_,ret,_⟩ := pick.call
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,⟨receipts,Refusal.ordered r.path saved⟩,
    Advance.ordered r.path (Echo.returned ret),code,ports⟩

#print axioms Dispatch.successors
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
