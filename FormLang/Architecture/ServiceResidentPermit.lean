import FormLang.Architecture.ServiceResidentRenew
import FormLang.Architecture.ServiceResidentPermitClosing
import FormLang.Architecture.ServiceResidentPermitFail
import FormLang.Architecture.ServiceResidentPermitPrice
import FormLang.Architecture.ServiceResidentPermitRegisters
import FormLang.Architecture.ServiceResidentPermitSearch
import FormLang.Architecture.ServiceResidentPermitState

/-! A session's original enabled mask reaches every selected CPU and the
reader after NEXT. This checks a request against that mask, not how the
session was authenticated or whether a new request ever arrives. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Use `Permit.Series.atIndex` with `Permit.search_iff` on a drained row.
The approved terminal row instead carries a STOP (`Permit.Series.closing`). -/
theorem Dispatch.permitted {ram cpu plan x inputs st tail j h b bs}
    {t : Sys.KResident.Stream.Trace} {u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st (ServiceResident.Grant.offered t.input tail) j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (approved : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (actual : Relay.execute x ie st (ServiceResident.Grant.offered t.input tail) irq q = some (z,replies))
    (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots ns, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Permit.Series ram x inputs h.nonce h.enabled st (ServiceResident.Grant.offered t.input tail) j
        (Traffic.schedule h (b::bs)) t.entries xs slots ns rs ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last ∧ Notify.Marker last.m.mem ∧
      last.m.mem 0x109000 = 0 ∧ Renew.Literal last.m.mem ∧ last.r 15 = h.enabled := by
  obtain ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,series,code,ports,final,off,done⟩ :=
    a.renewed boot approved actual stop
  obtain ⟨allow,lastMask⟩ := Permit.enrolled boot a.packets actual stop r
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,⟨series,allow⟩,code,ports,final,off,done,lastMask⟩

#print axioms Dispatch.permitted
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
