import FormLang.Architecture.ServicePilotProbeTimer

namespace FormLang.Architecture.ServiceResidentWitnessElf.ProbeFrame
open ServicePilotProbeCall (after Back)
open ServicePilotProbeSetup (prepare)
open ServicePilotReset (suspended)

/-- The last interrupt point still refers to the original saved caller. -/
private theorem frame {ram x v ra credit u y tr z out}
    (s : ServicePilotCallerFrame.Saved (prepare x v ra))
    (p : ServicePilotProbePoint.Point ram (prepare x v ra) v credit u y)
    (r : ServicePilotProbeRetire.Retired y tr z) (b : Back ram x v ra z out)
    (a : Nat) (ha : 0x11b020 ≤ a) : (after x v ra out).m.mem a = x.m.mem a := by
  have high (i : Nat) (hi : 0x117000 ≤ i) :
      z.m.mem i = (ServicePilotCallerFrame.before (prepare x v ra)).m.mem i := by
    refine Eq.trans (r.keep i ?_ ?_ ?_ ?_) (p.controller i hi)
    · intro t
      cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega
    · unfold BootInterrupt.current; omega
    · simp [BootPair.token]; omega
    · omega
  have sp : suspended z = suspended (ServicePilotCallerFrame.before (prepare x v ra)) :=
    high 0x117010 (by decide)
  have limit := s.limit
  refine Eq.trans (ServicePilotRestoreRaw.off out (prepare x v ra).m.mem (a := a)
    (by unfold ServicePilotKeptMasked.Masked; omega)) ?_
  rw [b.handoff.finished.caller a (by omega), high a (by omega), s.controller a ha]
  change X86.upd (X86.upd x.m.mem 0x117000 v) 0x11b018 ra a = _
  simp [X86.upd, show a ≠ 0x117000 by omega, show a ≠ 0x11b018 by omega]

theorem fault {ram x scratch gf u y z out}
    (r : ServicePilotProbeCall.Fault ram x scratch gf u y z out)
    (a : Nat) (ha : 0x11b020 ≤ a) : (after x 6 0x1003b8 out).m.mem a = x.m.mem a :=
  frame r.entered.started.saved r.entered.point r.retired r.returned a ha

theorem timer {ram x p u a b y w t z out}
    (r : ServicePilotProbeTimer.Path ram x p u a b y w t z out)
    (i : Nat) (hi : 0x11b020 ≤ i) : (after x 32 0x1003c9 out).m.mem i = x.m.mem i :=
  frame r.entered.started.saved r.one r.retired r.returned i hi

#print axioms fault
#print axioms timer
end FormLang.Architecture.ServiceResidentWitnessElf.ProbeFrame
