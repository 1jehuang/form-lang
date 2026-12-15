import FormLang.Architecture.ServicePilotProbeHandoff
import FormLang.Architecture.ServicePilotTickReady

namespace FormLang.Architecture.ServicePilotProbeArm
open Backend.X64
open ServicePilotRecurring (counter)

/-- Restore the normal service vector in the returned probe state. -/
def arm (w : XSt) := w.setM 0x117000 129

theorem only (w : XSt) (a : Nat) (hne : a ≠ 0x117000) : (arm w).m.mem a = w.m.mem a := by
  simp [arm, XSt.setM, X86.upd, hne]

theorem count (w : XSt) : counter (arm w) = counter w :=
  only w _ (by decide)

theorem ready {ram x z out} (h : ServicePilotProbeHandoff.Handoff ram x 32 z out) :
    ServicePilotTickReady.Ready ram (arm (ServicePilotProbeHandoff.next x out)) := by
  refine ⟨⟨h.source.transport ?_ (only _ _ (by decide)),
    (only _ _ (by decide)).trans h.peer, rfl⟩, ?_, ?_, (only _ _ (by decide)).trans h.idle⟩
  · intro a ha
    have := ServicePilotTableRun.cell_range ha
    exact only _ a (by omega)
  · intro a lo hi
    rw [Scrub.Low.byte, only _ (cell a) (by unfold cell; omega)]
    exact h.clean.arena a lo hi
  · intro a lo hi
    exact (only _ a (by omega)).trans (h.text a lo hi)

#print axioms only
#print axioms count
#print axioms ready
end FormLang.Architecture.ServicePilotProbeArm
