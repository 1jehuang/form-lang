import FormLang.Architecture.ServiceResidentTransmitFrame

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)

/-- Every transmit prefix preserves the resident certificates and UART setup. -/
theorem Trail.clean {ram e fs bank v i out st n t} (r : Trail st n (initial v i out) t)
    (s : Controller.Sanitized ram e fs v) (a : Admission.Holds bank v) (p : Ports v) :
    Controller.Sanitized ram e fs (machine t) ∧ Admission.Holds bank (machine t) ∧
    Answer.ticket (machine t) = Answer.ticket v ∧ Ports (machine t) ∧
    (machine t).r 5 = v.r 5 := by
  obtain ⟨_, _, mem, regs⟩ := r.frame
  rw [initial_machine] at mem regs
  have owner := regs 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨?_, a.transport (fun b _ _ => congrFun mem b), ?_, ?_, owner⟩
  · refine ⟨?_, s.fresh.transport (fun b _ => congrFun mem b),
      s.pending.transport (fun b _ _ => congrFun mem b), ?_⟩
    · intro b lo hi
      rw [← s.stage b lo hi, byte, byte, mem]
    · intro d hd
      rw [← s.slot d hd, byte, byte, mem]
  · simp only [Answer.ticket, Publish.ack, mem, owner]
  · exact ⟨(regs 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.1,
      (regs 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans p.2⟩

#print axioms Trail.clean

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
