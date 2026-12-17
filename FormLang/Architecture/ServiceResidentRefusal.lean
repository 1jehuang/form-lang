import FormLang.Architecture.ServiceResidentRefusalSeries
import FormLang.Architecture.ServiceResidentRefusalSharp

/-! One fixed 64-bit instruction clock per issued reply, through successful
owner release or failed transmission/acknowledgment and debug OUT. The
alternate tapes start at the reached publication. This does not assume
that they reach that CPU from boot or that the platform delivers bytes. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- Preserve the same rows as the charged, acknowledged schedule, adding
the live failure continuation at each occurrence. Use Series.atIndex for
the single-clock witnesses, Exchange.cut at an arbitrary elapsed time,
and Exchange.erased at the failure OUT. Echo.invoice applies to rows.rows. -/
theorem Dispatch.dialogue {ram cpu plan x inputs st tail j h b bs}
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
      Reclaim.Object last.m.mem ∧ Transmit.Ports last := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,r⟩ := a.issued actual stop
  obtain ⟨slots,order,sent,code,ports⟩ := Transmit.scheduled r boot actual stop served.picked
  obtain ⟨ns,receipts⟩ := Echo.scheduled r served.picked approved sent tail
  have saved := Refusal.boot boot a.packets actual stop served
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,⟨receipts,Refusal.ordered r.path saved⟩,code,ports⟩

#print axioms Dispatch.dialogue
end FormLang.Architecture.ServiceResidentWitnessElf.Issue
