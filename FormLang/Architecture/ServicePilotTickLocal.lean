import FormLang.Architecture.ServicePilotTickFinish
import FormLang.Architecture.ServicePilotPeerIdle
import FormLang.Architecture.ServicePilotActiveOnly

namespace FormLang.Architecture.ServicePilotTickLocal
open Backend.X64 X86
open ServicePilotInvokeSafety (SafeCall)
open ServicePilotGuestDecode (leave)
open ServicePilotRetirement (callee pilot_checks)
open ServicePilotLoadedRun (load)
open ServicePilotWitnessElf (pilot)
open ServicePilotActiveOnly (EmptyPSC stable prime_inactive psc_at)

/-- Synchronization covers inactive TLB tags. Inactive PSC entries must
separately be absent at the last guest boundary. -/
theorem returned {ram s prev q next b u z out m credit w v o}
    (call : SafeCall ram s prev q next b u z out m)
    (sync : ServicePilotTickSync.Sync credit z w)
    (done : ServicePilotTickFinish.Done ram s prev q u w v o)
    (empty : ∀ p, p ≠ 0 → EmptyPSC p w) :
    ServicePilotReentry.Local (ServicePilotRestoreRaw.raw o
      (ServicePilotRecurring.input prev q s.layout).m.mem) := by
  have ctl := ServicePilotTickTag.control sync.ready .ret
  have active : pcid w.m = 0 := by
    rw [pcid, sync.job, ServicePilotSupContext.pilot_cr3]; rfl
  have post : pcid (leave w).m = 0 := by rw [leave, pcid, ctl.1]; exact active
  have st := stable done.ret.ready done.exit.retired
  let c := callee pilot (load pilot ram) v w s.gf
  have cr : c.m.cr3 = (leave w).m.cr3 := st.cr3
  have zero : pcid c.m = 0 := by rw [pcid, cr]; exact post
  have cold (p : Nat) (ne : p ≠ 0) : c.m.tlb p = fun _ => none := by
    have other : p ≠ pcid w.m := by rwa [active]
    exact (congrFun st.tlb p).trans (prime_inactive (x := leave w) done.ret.ready p
      (by rwa [post]) ((ctl.2 p other).trans (sync.inactive p other)))
  have keep := ServicePilotRecurring.retained_at pilot_checks call.execution.start.context
    done.endpoint done.exit
  have localOut : ServicePilotReentry.Local o := by
    refine ⟨?_, fun p ne => (psc_at (empty p ne) done.target).2,
      keep.pkru.trans (st.pkru.trans sync.key), ?_, keep.cpl.trans done.exit.terminal.cpl⟩
    · intro p ne a
      have other : p ≠ pcid c.m := by rwa [zero]
      exact (keep.inactive p other a).trans (congrFun (cold p ne) a)
    · rw [pcid, keep.cr3]; exact zero
  exact ⟨localOut.tlb, localOut.psc, localOut.pkru, localOut.pcid, localOut.cpl⟩

#print axioms returned
end FormLang.Architecture.ServicePilotTickLocal
