import FormLang.Architecture.ServiceResidentTerminal
import FormLang.Architecture.ServiceResidentExpired

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open BootInterrupt ServicePilotPrefixTimer ServiceResidentWitnessElf
open ServicePilotInvokeSafety (SafeCall)

/-- The refused call supplies the tables even with arbitrary prior bytes outside the raw view. -/
theorem expired_ready {ram s prev q next b u z out m}
    {cl : SafeCall ram s prev q next b u z out m} {t d irr i j k o}
    (h : ServiceResidentWitnessElf.Expired.Failure cl t d irr i j k o) (old : Nat → Nat) :
    ServiceResidentPages.Ready ServiceResidentWitnessElf.resident
      (ServicePilotLiveDecode.bytes (ServicePilotRestoreRaw.raw o old)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, x, _, _, point, refused, _⟩ := h.path
  obtain ⟨delivery, handler, stop⟩ := refused
  obtain ⟨sup, ctx⟩ := ServicePilotExitBridge.primed_warm (Same.ready point.matched.sync.ready)
  obtain ⟨w, call⟩ := ServicePilotExitBridge.issued_probe (irq := entry x _ s.gf) resident_checks.handler
    (sup.saved ctx (BootGate.trap .timer _ s.gf)) delivery.saved handler
  have eq : w = o := congrArg Prod.snd (Option.some.inj (call.issued.symm.trans stop.issued))
  subst w
  exact Controller.table_ready (ServicePilotRestoreRaw.byteTables call.supervisor.live.tables old)

#print axioms expired_ready
end FormLang.Architecture.ServiceResidentWipe.Scrub
