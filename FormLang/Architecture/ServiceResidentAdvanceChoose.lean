import FormLang.Architecture.ServiceResidentAdvanceLeaf
import FormLang.Architecture.ServiceResidentAdvanceProbe
import FormLang.Architecture.ServiceResidentAdvanceGate

namespace FormLang.Architecture.ServiceResidentWitnessElf.Advance
open Backend.X64
open ServicePilotLiveDecode (bytes)
open ServicePilotWirePoll (Status)
open ServiceResidentWipe
open Sys.KResident (Entry)
open Packet (Code)
open Sys.KReady.Progress (Call Invocation maskFlag Fragment Round)
open Sys.Kernel (CUR)
/-- A selector hit reaches exactly the guard, then lands at the next
packet instruction. Keep the guard CPU as the witness of the last store. -/
structure Chosen (x y : XSt) (m : Nat) (c : Call) : Prop where
  pick : Scheduler.Pick x y m c
  guard : ∃ u, Span (26+16*c.probes) (.caller ⟨0x11e541,x⟩) (.gate (Gate.entry u)) ∧
    Gate.Accepted u y c.owner
  path : Route (43+16*c.probes) (.caller ⟨0x11e541,x⟩) (.gate ⟨0x11e5ad,y⟩)

theorem selected {x : XSt} {ptr m c} (code : Code x.m.mem) (sp : x.r RSP = 0x11af90)
    (active : Scheduler.Active x ptr m) (inv : Invocation 16 64 ptr (maskFlag m) c)
    (yes : c.output.regs 20 = 1) : ∃ y, Chosen x y m c := by
  obtain ⟨y,pick⟩ := Scheduler.pick active sp inv yes
  obtain ⟨u,w,nat,ra,g,i,post,text,map,trail⟩ := Gate.returned (Issue.guard code) sp pick
  have ok : Gate.Accepted (exec1 .ret w) y c.owner := ⟨text,map,g,i,post,trail⟩
  have atGate : Span (26+16*c.probes) (.caller ⟨0x11e541,x⟩)
      (.gate (Gate.entry (exec1 .ret w))) := by
    rw [show 26+16*c.probes = 3+(22+16*c.probes+1) by omega]
    exact (probe code sp).join (called (site := .probe) sp active.toTable nat ra)
  refine ⟨y,pick,⟨_,atGate,ok⟩,?_⟩
  rw [show 43+16*c.probes = 26+16*c.probes+17 by omega]
  exact atGate.thenRoute (guard_path ok)

#print axioms Chosen
#print axioms selected

end FormLang.Architecture.ServiceResidentWitnessElf.Advance
