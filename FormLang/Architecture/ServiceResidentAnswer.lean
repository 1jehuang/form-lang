import FormLang.Architecture.ServiceResidentAnswerService
import FormLang.Architecture.ServiceResidentAnswerRefusal

/-! The fixed sequential resident projection from a nonempty dispatch through
each pre-send frontier. These counts exclude UART traffic and shutdown. -/
namespace FormLang.Architecture.ServiceResidentWitnessElf.Issue

theorem Result.answers {ram cpu plan x ie st d irq q v replies h b y inputs bs t u n j last rs xs a k}
    (r : Result ram x inputs h b bs t u n st j y v last rs xs a k)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (.active v,replies))
    (pick : Submit.Picked h b y v) :
    Packet.Each (Answer.Verified ram inputs h.nonce) t.entries xs ∧ Reclaim.Object last.m.mem := by
  obtain ⟨rows,code⟩ := r.reclaimed boot actual pick
  exact ⟨rows.map (fun _ _ h => Answer.verified h),code⟩

/-- Retain the approved stream, selected CPUs, service cost and exact pre-send
cost on one witness. Repeated owners are matched by occurrence, not by name. -/
theorem Dispatch.answered {ram cpu plan x inputs st d j h b bs t u n p lo hi ie irq q z replies}
    (a : Dispatch ram x inputs st d j h b bs t u n p lo hi)
    (boot : Startup.Run ram cpu plan x)
    (actual : Relay.execute x ie st d irq q = some (z,replies)) (stop : Relay.Terminal z) :
    ∃ y v last rs xs control service, z = .active v ∧
      Result ram x inputs h b bs t u n st j y v last rs xs control service ∧
      Packet.Each (Answer.Verified ram inputs h.nonce) t.entries xs ∧ Reclaim.Object last.m.mem ∧
      control+service+Answer.bill t.entries = Gate.price rs + Packet.bill t.entries +
        Issue.bill t.entries xs + ((t.entries.filterMap ServiceResidentCalls.work).map
          ServiceResident.price).sum + Answer.bill t.entries ∧
      1033*(b::bs).length+service ≤ control+service+Answer.bill t.entries ∧
      control+service+Answer.bill t.entries ≤ 13975*(b::bs).length+service := by
  obtain ⟨_,_,y,v,_,last,rs,xs,c,k,_,_,_,rfl,served,result⟩ := a.issued actual stop
  obtain ⟨answers,code⟩ := result.answers boot actual served.picked
  exact ⟨y,v,last,rs,xs,c,k,rfl,result,answers,code,Answer.invoice result⟩

#print axioms Result.answers
#print axioms Dispatch.answered

end FormLang.Architecture.ServiceResidentWitnessElf.Issue
