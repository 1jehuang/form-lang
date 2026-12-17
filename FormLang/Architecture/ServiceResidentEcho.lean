import FormLang.Architecture.ServiceResidentEchoAlternative
import FormLang.Architecture.ServiceResidentEchoBind
import FormLang.Architecture.ServiceResidentEchoDuplex
import FormLang.Architecture.ServiceResidentEchoInvoice
import FormLang.Architecture.ServiceResidentEchoPost
import FormLang.Architecture.ServiceResidentEchoSeparate
import FormLang.Architecture.ServiceResidentEchoSharp

/-! Reply and acknowledgment in the fixed 64-bit resident projection.
The successful schedule and raw receive stream are shared by all rows.
This is a per-occurrence instruction proof, not continuous native execution,
physical serial delivery, elapsed time or C reachability. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Transmit (Slot)

/-- At terminal dispatch, execute the ACK from the exact CPU, output prefix
and status cursor of each send. Use Echo.Rows.atIndex for a receipt and
Echo.alternate to replace the tapes after a reached send. The session and
launch tape are those of Grant.execute_issued, with no per-slot split. -/
theorem Dispatch.acknowledged {ram cpu plan x inputs st tail j h b bs}
    {t : Sys.KResident.Stream.Trace} {u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st (ServiceResident.Grant.offered t.input tail) j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (approved : Sys.KResident.Session t.input t.output h (b::bs) t.entries u)
    (actual : Relay.execute x ie st (ServiceResident.Grant.offered t.input tail) irq q = some (z,replies))
    (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots ns, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Echo.Rows ram inputs h.nonce st (ServiceResident.Grant.offered t.input tail) j
        (Traffic.schedule h (b::bs)) t.entries xs slots ns ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last ∧
      let total := control+service+Answer.bill t.entries+(slots.map Slot.cost).sum+ns.sum
      total = Gate.price rs + Packet.bill t.entries + Issue.bill t.entries xs +
        ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum +
        Answer.bill t.entries + (slots.map Slot.cost).sum + ns.sum ∧
      1806*(b::bs).length+service ≤ total ∧ total ≤ 6656020119*(b::bs).length+service ∧
      total ≤ 20119*(b::bs).length+service+8*j := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,r⟩ := a.issued actual stop
  obtain ⟨slots,order,sent,code,ports⟩ := Transmit.scheduled r boot actual stop served.picked
  obtain ⟨ns,receipts⟩ := Echo.scheduled r served.picked approved sent tail
  exact ⟨y,v,last,rs,xs,c,k,slots,ns,rfl,r,order,receipts,code,ports,Echo.invoice r order receipts⟩

#print axioms Dispatch.acknowledged

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
