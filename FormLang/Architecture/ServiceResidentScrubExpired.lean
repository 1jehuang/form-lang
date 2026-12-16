import FormLang.Architecture.ServiceResidentScrubPath
import FormLang.Architecture.ServiceResidentScrubGuest
import FormLang.Architecture.ServiceResidentScrubRefusal

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open ServicePilotInvokeSafety (SafeCall)

/-- The third timer refusal preserves both resident cleanup instruction ranges. -/
theorem expiration {ram s prev q next b u z out m} {cl : SafeCall ram s prev q next b u z out m}
    {t d irr i j k o} (h : ServiceResidentWitnessElf.Expired.Failure cl t d irr i j k o)
    (a : Nat) (loc : a < 0x101000 ∨ (0x11e000 ≤ a ∧ a < 0x11f000)) :
    o.m.mem a = (ServicePilotRecurring.input prev q s.layout).m.mem a := by
  rcases loc with lo | hi
  · obtain ⟨_, _, _, _, first, _, _, _, _, _, both, _, _, _, live, _, point,
      ⟨delivery, handler, stop⟩, _⟩ := h.path
    have matched := both.point.matched
    exact (refusal point.matched.sync.ready delivery handler stop a (.inl lo)).trans
      ((replay_low cl matched.reference matched.sync live a lo).trans
        ((twice_low cl first both a lo).trans (guest_low cl.execution.start a lo)))
  · exact h.before a (by omega)

#print axioms expiration
end FormLang.Architecture.ServiceResidentWipe.Scrub
