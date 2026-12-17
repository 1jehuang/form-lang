import FormLang.Architecture.ServiceResidentReclaimFirst
import FormLang.Architecture.ServiceResidentReclaimService
import FormLang.Architecture.ServiceResidentReclaimErasure
import FormLang.Architecture.ServiceResidentReclaimFailure

/-! Fetch and execute the post-guest reset on the same stopped, nonempty
stream as Grant.execute_issued. This is the fixed sequential projection:
the guest invocation and cache preparation remain explicit interfaces. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

/-- No reset-code hypothesis on individual calls. Derive it from startup,
the reached active relay cut and the ordered controller execution. -/
theorem Result.reclaimed {ram cpu plan x ie st d irq q v replies h b y inputs bs t u n j last rs xs a k}
    (r : Result ram x inputs h b bs t u n st j y v last rs xs a k)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,replies))
    (pick : Submit.Picked h b y v) :
    Packet.Each (Reclaim.Verified ram inputs h.nonce) t.entries xs ∧ Reclaim.Object last.m.mem := by
  obtain ⟨objs,endCode⟩ := (Reclaim.initial boot actual pick r).completion r.path
  exact ⟨Reclaim.ordered objs r.transfers,endCode⟩

/-- Apply directly to the dispatch supplied by the grant and any terminal
relay run. The service invoice already includes the reset and readback. -/
theorem Dispatch.reclaimed {ram cpu plan x inputs st d j h b bs t u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (z,replies)) (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Packet.Each (Reclaim.Verified ram inputs h.nonce) t.entries xs ∧ Reclaim.Object last.m.mem := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,result⟩ := a.issued actual stop
  exact ⟨y,v,last,rs,xs,c,k,rfl,result,result.reclaimed boot actual served.picked⟩

#print axioms Result.reclaimed
#print axioms Dispatch.reclaimed

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
