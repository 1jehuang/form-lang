import FormLang.Architecture.ServiceResidentNotifyAll
import FormLang.Architecture.ServiceResidentNotifyBounds
import FormLang.Architecture.ServiceResidentNotifyErase
import FormLang.Architecture.ServiceResidentNotifyMaximum
import FormLang.Architecture.ServiceResidentNotifyMinimum
import FormLang.Architecture.ServiceResidentNotifySchedule
import FormLang.Architecture.ServiceResidentNotifyScheduled
import FormLang.Architecture.ServiceResidentNotifySeries
import FormLang.Architecture.ServiceResidentNotifyToken

/-! One projected cycle per approved occurrence. A successful drained
selector emits NEXT on the same status tape and resumes at the mask
reader. This is not a continuous execution between projected cycles. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Select the indexed row with `Notify.Series.atIndex`. Both the reply
and the conditional NEXT writer use intervals of this same schedule. -/
theorem Dispatch.notified {ram cpu plan x inputs st tail j h b bs}
    {t : Sys.KResident.Stream.Trace} {u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st (ServiceResident.Grant.offered t.input tail) j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (approved : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (actual : Relay.execute x ie st (ServiceResident.Grant.offered t.input tail) irq q = some (z,replies))
    (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots ns, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Notify.Series ram x inputs h.nonce st (ServiceResident.Grant.offered t.input tail) j
        (Traffic.schedule h (b::bs)) t.entries xs slots ns rs ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last ∧ Notify.Marker last.m.mem ∧
      last.m.mem 0x109000 = 0 := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,r⟩ := a.issued actual stop
  obtain ⟨slots,order,due⟩ := Notify.timing r
  obtain ⟨occ,code,ports⟩ := Transmit.occurrences r boot actual stop served.picked
  obtain ⟨ns,receipts⟩ := Echo.scheduled r served.picked approved (Transmit.rows occ order) tail
  have saved := Refusal.boot boot a.packets actual stop served
  obtain ⟨_,_,_,_,_,pick,_⟩ := served.picked.first
  obtain ⟨_,ret,_⟩ := pick.call
  obtain ⟨markers,final⟩ := (Notify.initial boot actual served).completion r.path
  obtain ⟨dormant,off⟩ := Notify.dormant (Notify.inactive boot actual served) r.path
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,
    ⟨⟨receipts,Refusal.ordered r.path saved⟩,Advance.ordered r.path (Echo.returned ret),
      markers,dormant,due⟩,code,ports,final,off⟩

#print axioms Dispatch.notified
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
