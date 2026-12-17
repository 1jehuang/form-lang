import FormLang.Architecture.ServiceResidentTransmitPorts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Both argument sequences preserve the port operands across CALL, the
native scheduler body and RET in the resident projection. -/
theorem returned {s x y m c} (p : Ports x) (r : Scheduler.Returned s x y m c) : Ports y := by
  obtain ⟨_, w, run, _, rfl⟩ := r.path
  have push (t : XSt) : Ports t → Ports (exec1 (.push 0) t) := by
    intro h
    have store (u : XSt) : (x86 (.st RSP 0) u).r = u.r := by
      simp only [x86, X86.step]
      split <;> rfl
    simp only [Ports, exec1, store]
    exact ⟨h.1, h.2⟩
  have args : Ports (Scheduler.enter s x) := by
    have h := push ((Scheduler.arguments s x).set 0 (s.pc + 5)) (by
      cases s <;> exact ⟨p.1, p.2⟩)
    exact ⟨h.1, h.2⟩
  exact ⟨(run.preserved 3 (by decide)).trans args.1,
    (run.preserved 12 (by decide)).trans args.2⟩

theorem picked {x y m c} (p : Ports x) (r : Scheduler.Pick x y m c) : Ports y := by
  obtain ⟨_, call, _, _, rfl⟩ := r.call
  have q := returned p call
  exact ⟨q.1, q.2⟩

theorem missed {x y m c} (p : Ports x) (r : Scheduler.Miss x y m c) : Ports y :=
  returned p r.call

#print axioms returned
#print axioms picked
#print axioms missed

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
