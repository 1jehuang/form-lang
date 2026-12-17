import FormLang.Architecture.ServiceResidentRenew

namespace FormLang.Architecture.ServiceResidentWitnessElf.Permit
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S Core machine point)
open Packet (Code)
open Sys.KResident (putLE Entry)

/-- Parsing and debit preserve R15 in the resident projection. -/
theorem issue {x e y w} (a : Issue.Execution x e y w) : w.r 15 = x.r 15 := by
  exact (a.path.regs 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans (a.parsed.result.path.frame.regs 15 (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Packing the answer preserves R15. -/
theorem publish {x e v} (a : Answer.Publication x e v) : v.r 15 = x.r 15 := by
  have same := a.path.regs
  rw [Answer.entry_cpu] at same
  exact same 15 (by decide) (by decide) (by decide) (by decide)

#print axioms issue
#print axioms publish

end FormLang.Architecture.ServiceResidentWitnessElf.Permit
