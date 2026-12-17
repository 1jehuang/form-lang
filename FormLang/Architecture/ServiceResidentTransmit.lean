import FormLang.Architecture.ServiceResidentTransmitAttain
import FormLang.Architecture.ServiceResidentTransmitIndex
import FormLang.Architecture.ServiceResidentTransmitInvoice
import FormLang.Architecture.ServiceResidentTransmitRefusal
import FormLang.Architecture.ServiceResidentTransmitReplay

/-! Response transmission in the fixed 64-bit resident projection. Actual
issue occurrences determine both the pre-send CPUs and the ordered UART
intervals. This accounts for TX, not ACK execution, elapsed time or C reachability. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue
open Transmit (Slot)

/-- Lift a terminal nonempty dispatch to the same approved rows, with the
complete 35-byte send at every chronological occurrence. Use Rows.atIndex
for an individual response; Source.total also covers arbitrary status
streams at that publication, including permanent refusal. -/
theorem Dispatch.transmitted {ram cpu plan x inputs st d j h b bs t u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (z,replies)) (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service slots, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Transmit.Timed h.nonce st j (Traffic.schedule h (b::bs)) 0 t.entries slots ∧
      Transmit.Rows ram inputs h.nonce st j (Traffic.schedule h (b::bs)) t.entries xs slots ∧
      Reclaim.Object last.m.mem ∧ Transmit.Ports last ∧
      let total := control+service+Answer.bill t.entries+(slots.map Slot.cost).sum
      total = Gate.price rs + Packet.bill t.entries + Issue.bill t.entries xs +
        ((t.entries.filterMap ServiceResidentCalls.work).map ServiceResident.price).sum +
        Answer.bill t.entries + (slots.map Slot.cost).sum ∧
      1522*(b::bs).length+service ≤ total ∧ total ≤ 4480017319*(b::bs).length+service ∧
      total ≤ 17319*(b::bs).length+service+8*j := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,result⟩ := a.issued actual stop
  obtain ⟨slots,order,rows,code,ports⟩ :=
    Transmit.scheduled result boot actual stop served.picked
  exact ⟨y,v,last,rs,xs,c,k,slots,rfl,result,order,rows,code,ports,Transmit.invoice result order⟩

#print axioms Dispatch.transmitted

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
