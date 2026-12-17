import FormLang.Architecture.ServiceResidentAdvanceBlocks
import FormLang.Architecture.ServiceResidentAdvanceNative
import FormLang.Architecture.ServiceResidentAdvanceStack
import FormLang.Architecture.ServiceResidentAdvanceBegin
import FormLang.Architecture.ServiceResidentAdvanceLink
import FormLang.Architecture.ServiceResidentAdvanceFlag
import FormLang.Architecture.ServiceResidentAdvanceFound
import FormLang.Architecture.ServiceResidentAdvanceLoop
import FormLang.Architecture.ServiceResidentAdvanceRestore

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- All generated instructions, with each rule checked at its actual PC. -/
theorem certified : Block 0 Sys.KReady.X64.program :=
  (((((saves.append prologue).append follow).append flag).append success).append
    repeatScan).append restores

/-- Follow the supplied native execution, then return via the word in its
own CALL slot. There is no extra step at either representation boundary. -/
theorem called {site : Scheduler.Site} {x p m w u cost ticks}
    (sp : x.r RSP = 0x11af90) (tab : Scheduler.Table x p m)
    (a : Sys.KReady.X64.Native (Scheduler.enter site x) w u cost ticks)
    (ra : w.m.mem (w.r RSP) = site.pc+5) :
    Span (ticks+1) (.native 0 (Scheduler.enter site x)) (resume (site.pc+5) (exec1 .ret w)) := by
  obtain ⟨g,h⟩ := region (Scheduler.entered site sp) tab
  obtain ⟨seg,_,_,_⟩ := certified.walk a.run g h
  refine seg.join (Span.one ?_ ?_ ?_)
  · intro i hf
    cases Option.some.inj (hf.symm.trans a.ret)
    trivial
  · rw [step,a.ret]
    change some (resume (w.m.mem (w.r RSP) % 2^64) (exec1 .ret w)) = _
    rw [ra,Nat.mod_eq_of_lt (by cases site <;> decide : site.pc+5 < 2^64)]
  · cases site <;> exact fun _ _ _ => rfl

#print axioms certified
#print axioms called

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
