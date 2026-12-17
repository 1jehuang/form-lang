import FormLang.Architecture.ServiceResidentAnswer

namespace FormLang.Architecture.ServiceResidentWitnessElf.Transmit
open Backend.X64
open Dispatch.Low (touch)
open Packet (Code)
open Scrub.Low (byte)
open Sys.KResident (Entry)
open ServicePilotWirePoll (Status)
/-- Actual callee-saved operands of the seven status and data OUT loops.
No replacement or reinstallation of the port registers is performed. -/
def Ports (x : XSt) : Prop := x.r 3 = 0x3fd ∧ x.r 12 = 0x3f8

/-- Admission and publication do not use the port registers as scratch. -/
theorem issue {x e y w} (p : Ports x) (a : Issue.Execution x e y w) : Ports w := by
  have prev := a.parsed.result.path.frame.regs
  constructor
  · exact (a.path.regs 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((prev 3 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans p.1)
  · exact (a.path.regs 12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide)).trans ((prev 12 (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)).trans p.2)

theorem publish {x e v} (p : Ports x) (a : Answer.Publication x e v) : Ports v := by
  have same := a.path.regs
  rw [Answer.entry_cpu] at same
  exact ⟨(same 3 (by decide) (by decide) (by decide) (by decide)).trans p.1,
    (same 12 (by decide) (by decide) (by decide) (by decide)).trans p.2⟩

#print axioms issue
#print axioms publish

end FormLang.Architecture.ServiceResidentWitnessElf.Transmit
