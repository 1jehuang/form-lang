import FormLang.Architecture.ServiceResidentRenewBoot
import FormLang.Architecture.ServiceResidentRenewPrice
import FormLang.Architecture.ServiceResidentRenewSchedule
import FormLang.Architecture.ServiceResidentRenewSearch
import FormLang.Architecture.ServiceResidentRenewSession
import FormLang.Architecture.ServiceResidentRenewTime

/-! A projection from each publication into the next mask reader. Only
the last occurrence is anchored to STOP and DONE on the approved tapes.
No continuity between publications or interrupt fairness is assumed. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Use `Renew.Series.shutdown` for the last occurrence on the approved
schedule and `Renew.prefix_run` for arbitrary tapes at a drained row. -/
theorem Dispatch.renewed {ram cpu plan x inputs st tail j h b bs}
    {t : Sys.KResident.Stream.Trace} {u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st (ServiceResident.Grant.offered t.input tail) j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (approved : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (actual : Relay.execute x ie st (ServiceResident.Grant.offered t.input tail) irq q = some (z,replies))
    (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots ns, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Renew.Series ram x inputs h.nonce st (ServiceResident.Grant.offered t.input tail) j
        (Traffic.schedule h (b::bs)) t.entries xs slots ns rs ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last ∧ Notify.Marker last.m.mem ∧
      last.m.mem 0x109000 = 0 ∧ Renew.Literal last.m.mem := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,r⟩ := a.issued actual stop
  obtain ⟨slots,order,due,ending⟩ := Renew.timing r
  obtain ⟨occ,code,ports⟩ := Transmit.occurrences r boot actual stop served.picked
  obtain ⟨ns,receipts⟩ := Echo.scheduled r served.picked approved (Transmit.rows occ order) tail
  have saved := Refusal.boot boot a.packets actual stop served
  obtain ⟨_,_,_,_,_,pick,_⟩ := served.picked.first
  obtain ⟨_,ret,_⟩ := pick.call
  obtain ⟨markers,final⟩ := (Notify.initial boot actual served).completion r.path
  obtain ⟨dormant,off⟩ := Notify.dormant (Notify.inactive boot actual served) r.path
  obtain ⟨literals,done⟩ := (Renew.initial boot actual served).completion r.path
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,
    ⟨⟨⟨receipts,Refusal.ordered r.path saved⟩,Advance.ordered r.path (Echo.returned ret),
      markers,dormant,due⟩,literals,ending,Echo.offered_trace approved tail⟩,
    code,ports,final,off,done⟩

#print axioms Dispatch.renewed
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
