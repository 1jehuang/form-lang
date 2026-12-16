import FormLang.Architecture.ServiceResidentStartup
import FormLang.Architecture.ServiceResidentScrubGuest
import FormLang.Architecture.ServiceResidentScrubSwitch
import FormLang.Architecture.ServiceResidentScrubReset

namespace FormLang.Architecture.ServiceResidentWipe.Scrub
open ServicePilotProbeCall (after Back)
open ServicePilotProbeSetup (prepare)
open ServicePilotReset (suspended)

private theorem back_low {ram x v ra credit u y tr z out}
    (s : ServicePilotCallerFrame.Saved (prepare x v ra))
    (p : ServicePilotProbePoint.Point ram (prepare x v ra) v credit u y)
    (r : ServicePilotProbeRetire.Retired y tr z) (b : Back ram x v ra z out)
    (a : Nat) (ha : a < 0x101000)
    (prior : y.m.mem a = (prepare x v ra).m.mem a) :
    (after x v ra out).m.mem a = x.m.mem a := by
  have keep (i : Nat) (hi : i < 0x101000 ∨ i = 0x117010) : z.m.mem i = y.m.mem i := by
    apply r.keep
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
    · unfold BootInterrupt.current; omega
    · simp [BootPair.token]; omega
    · omega
  have saved : suspended z = suspended (ServicePilotCallerFrame.before (prepare x v ra)) :=
    (keep 0x117010 (.inr rfl)).trans (p.controller _ (by decide))
  have reset := probe_low r.call.supervisor r.call.sp
    (saved.symm ▸ s.room) (saved.symm ▸ s.limit) (saved.symm ▸ s.align) b.handoff.finished a ha
  refine Eq.trans (ServicePilotRestoreRaw.off out (prepare x v ra).m.mem (a := a)
    (by unfold ServicePilotKeptMasked.Masked; omega)) ?_
  rw [reset, keep a (.inl ha), prior]
  change X86.upd (X86.upd x.m.mem 0x117000 v) 0x11b018 ra a = _
  simp [X86.upd, show a ≠ 0x117000 by omega, show a ≠ 0x11b018 by omega]

/-- The fixed resident startup projection preserves low words of its original PT_LOAD. -/
theorem startup_low {m x plan y} (boot : ServiceResidentWitnessElf.Startup.Run m x plan y)
    (a : Nat) (ha : a < 0x101000) : y.m.mem a =
    BootByteWalk.word (ServicePilotLoadedRun.load ServiceResidentWitnessElf.resident m) a := by
  obtain ⟨w,u,t,z,o,v,i,j,d,e,g,q,r,cold,fault,timer,rfl⟩ := boot.path
  have first := back_low fault.entered.started.saved fault.entered.point fault.retired
    fault.returned a ha (entered_low fault.entered a ha)
  have ticks := (resume_low timer.second timer.two.irq.ready a ha).trans
    ((resume_low timer.first timer.entered.point.irq.ready a ha).trans (entered_low timer.entered a ha))
  have second := back_low timer.entered.started.saved timer.one timer.retired timer.returned a ha ticks
  exact (ServicePilotProbeArm.only _ a (by omega)).trans (second.trans (first.trans (cold.low a ha)))

#print axioms startup_low
end FormLang.Architecture.ServiceResidentWipe.Scrub
