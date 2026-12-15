import FormLang.Architecture.ServicePilotPrefixTimer

namespace FormLang.Architecture.ServicePilotTickRebase
open Backend.X64 Sys.KBootPages ServicePilotPrefixTimer
open BootPair (token)
open ServicePilotWitnessElf (pilot)
open ServicePilotRetirement (flags)
open ServicePilotAcceptStep (iopl)

/-- Carry a live boundary to a later restore, retaining only IF and IOPL
from the restored flags while projecting CF, ZF and DF from the current state. -/
theorem rebase {mem u y pc k ref credit x v} (p : Prefix mem u y pc k ref)
    (fetch : ServicePilotOneLoad.Fetch mem x) (ready : BootCacheWalk.Ready pilot .a x.m)
    (sp : x.r RSP = y.r RSP) (job : x.m.cr3 = jobCR3 pilot .a)
    (root : x.m.mem (token false + 8) = y.m.mem (token false + 8))
    (peer : x.m.mem (token false + 16) = y.m.mem (token false + 16))
    (expected : x.m.mem 0x117000 = y.m.mem 0x117000)
    (ticks : x.m.mem (token false + 40) = credit)
    (inv : ServicePilotAcceptStep.Inv v) (cs : v.cs = 0x23) (ss : v.ss = 0x1b) :
    Prefix mem v x pc k credit := by
  refine ⟨fetch, ready, p.cost, p.code, ?_, ?_, p.selected, p.top, cs, ss, inv, ?_,
    root.trans (p.root.trans (p.job.trans job.symm)), peer.trans p.peer,
    expected.trans p.expected, ticks, job⟩
  · rw [sp]; exact p.stack
  · change 8 * (x.r RSP / 8) = x.r RSP
    rw [sp]; exact p.aligned
  · rw [inv.2.1, inv.2.2]
    change (flags x / 512 % 2 == 1) = true ∧ iopl (flags x) = 0
    unfold flags
    cases x.cf <;> cases x.zf <;> cases x.df <;> decide

end FormLang.Architecture.ServicePilotTickRebase
