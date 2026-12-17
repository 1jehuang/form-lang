import FormLang.Architecture.ServiceResidentReclaimDefs

namespace FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
open Backend.X64
open Dispatch.Low (Hit Stable touch)
open Gate (S)
open Packet (Code)
open ServiceResidentReset (address Stack Warm Written Scan Ready AtRet Clean)

variable {ram dev q} {c : XSt} {u z out steps w y}

/-- The linked packet text lies above the guest stack and outside the tables. -/
theorem guest_code (text : Code c.m.mem) (inv : Preemption.Invocation ram q c dev u z out steps)
    (done : ServiceResidentReset.Complete q w c out y) :
    Code (ServiceResidentReset.prime out).m.mem := by
  have hi := done.pre.hi
  rw [inv.fills.regs, inv.result.sp] at hi
  apply text.keep
  intro a lo top
  exact (inv.fills.off a (by
    intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega)).trans
    (inv.result.above a (by omega))

/-- Below the first table, preservation follows the interrupted guest path
rather than the above-stack frame. -/
theorem guest_low (a : Nat) (lt : a < 0x101000)
    (inv : Preemption.Invocation ram q c dev u z out steps)
    (done : ServiceResidentReset.Complete q w c out y) :
    (ServiceResidentReset.prime out).m.mem a = c.m.mem a := by
  have _ := done -- Keep the same handoff interface as guest_code.
  obtain ⟨_,_,cl,_,_,p,_,_,ep,exit⟩ := inv.run
  rw [inv.fills.off _ (by
        intro t; cases t <;> simp only [ServicePilotDenied.TableByte, Sys.KBootPages.root] <;> omega),
      ServiceResidentWipe.Scrub.at_low resident_checks inv.start.context ep exit a lt,
      ServiceResidentWipe.Scrub.path_low cl p a lt, inv.ref.entry,
      ServiceResidentWipe.Scrub.guest_low inv.start a lt]

#print axioms guest_code
#print axioms guest_low

end FormLang.Architecture.ServiceResidentWitnessElf.Reclaim
