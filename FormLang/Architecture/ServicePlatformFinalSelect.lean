import FormLang.Architecture.ServicePlatformExitSelect

namespace FormLang.Architecture.ServicePlatformFinalSelect
open Backend.X64 Sys.KBootPages

/-- B's final exit preserves A's inactive slot and clears B's before halting. -/
theorem halted {irq u y z : XSt} {k : Nat} (rd : BootExitToReset.Ready true irq u)
    (eff : Scrub.Low.Result .b u y) (br : ServiceDispatch.Branch true y z k)
    (dead : irq.m.mem 0x109000 = 0) :
    y.m.mem 0x109000 = 0 ∧
    (BootCallSite.reload BootCallSite.service z).r 0 = 0 ∧
    BootCallSite.nextPC BootCallSite.service z = BootCallSite.service.donePC ∧
    (BootCallSite.reload BootCallSite.service z).m.mem 0x109000 = 0 ∧
    (BootCallSite.reload BootCallSite.service z).m.mem 0x113000 = 0 := by
  have peer : y.m.mem 0x109000 = 0 := by
    rw [eff.frame _ (by unfold Scrub.Low.outside; decide)
      (by intro i hi; simp only [Scrub.Low.first, root]; omega),
      rd.rest _ (by unfold BootExitToReset.Outside; decide), dead]
  exact ⟨peer, br.selected.trans peer, br.pc.trans (ite_eq_left peer), br.peer.trans peer, br.dead⟩

#print axioms halted
end FormLang.Architecture.ServicePlatformFinalSelect
