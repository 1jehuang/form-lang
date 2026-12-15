import FormLang.Architecture.ServicePlatformPaid
import FormLang.Architecture.ServicePlatformPortBanner
import FormLang.Architecture.ServicePlatformPortRouted
import FormLang.Architecture.ServicePlatformPortJoin

/-! The two interrupt receipts and DONE share one chronological history.
The branch endpoint is the debug write itself, not a subsequent HLT. -/
namespace FormLang.Architecture.ServicePlatformPortHistory
open ServicePlatformPortOrder (Ordered)
open BootSerialReturn (Within)
open ServicePlatformDoneLive (start)
open Backend.X64StagedRun (wire)
open ServicePortLog (writes)

theorem history {initial ram x scratch gf retire B lsr j s last t regs n l r u}
    {p : ServiceRun.Pair Backend.X64ShippedAccept.staged B lsr}
    (h : ServicePlatform.Handoff initial ram) (w : Within B lsr)
    (d : ServicePlatformPaid.Complete ram x scratch gf retire p j s last t regs n l r u) :
    ∃ es, Ordered lsr u.reads es ∧ u.log = es ++ [.wr 0xf4 16] ∧ writes es = wire := by
  cases d.chain with
  | link _ _ _ gate one _ _ _ lastGate two _ _ first second cpu =>
    have a : Ordered lsr r.first.reads r.first.log := by
      rw [first]
      have row := ServicePlatformPortRouted.first p w gate.sample gate.serial one.settled.trace.route
      exact row
    have b : Ordered (fun i => lsr (r.first.reads+i)) r.second.reads r.second.log := by
      rw [d.reads.1, second]
      have row := ServicePlatformPortRouted.second p w lastGate.sample lastGate.serial two.settled.trace.route
      exact row
    obtain ⟨_,_,_,pair,_⟩ := two.settled.calls
    have ready := ServicePlatformSettleReady.ready two.settled.trace pair
    have ord : Ordered lsr (start r).reads (start r).log := ServicePlatformPortJoin.append a b
    have link : ServicePlatformFinalText.Linked (ServicePlatformInitBytes.byte r.cpu) := by
      rw [cpu]; exact ServicePlatformPaidFinal.text h lastGate two
    have live : ServicePlatformDoneEntry.Ready r.cpu := by
      rw [cpu]; exact ServicePlatformDoneEntry.dispatch ready two.branch
    have pc : (start r).pc = 0x101044 := by
      unfold start; rw [cpu]; exact two.next
    obtain ⟨es,ordered,log⟩ := ServicePlatformPortBanner.ordered d.report w live link pc ord
    refine ⟨es,ordered,log,?_⟩
    have written := d.report.written
    rw [log] at written
    simpa [writes] using written

#print axioms history
end FormLang.Architecture.ServicePlatformPortHistory
