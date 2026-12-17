import FormLang.Architecture.ServiceResidentCirculateBoundary

namespace FormLang.Architecture.ServiceResidentWitnessElf.Circulate
open Backend.X64
open ServicePilotWirePoll (Status)
open Enroll (S machine)
open Packet (Code)
open Sys.KService (Bank)
open Sys.KResident (Header Batch Entry State play Store History play_history)
open Sys.KReady.Progress (Call Round Drain Fragment Invocation drain_play maskFlag)
open ServicePilotRecurring (counter)
open ServicePilotLiveDecode (bytes)
open Sys.KService (Request)
open Sys.KServiceSession (Frame)
open Repeat (Channels)
open Resume (Work Report)

variable {ram : BootByteWalk.Bytes} {origin : XSt} {h : Header} {f : Controller.Inputs}
variable {n j m ptr : Nat} {s t : Bank} {x y : XSt} {e : Entry} {es : List Entry}
variable {first : Bool} {u w : Status} {io : Channels} {c last : Call} {cs : List Call}

theorem Boundary.select (p : Boundary ram origin h n s es x)
    (ring : Scheduler.Active x ptr (x.r 13))
    (inv : Invocation 16 64 ptr (maskFlag (x.r 13)) c)
    (yes : c.output.regs 20 = 1) (first : Bool) : ∃ y, Selection first x y c := by
  obtain ⟨y, hit⟩ := Advance.selected p.armed.code p.armed.sp ring inv yes
  obtain ⟨g, _, accepted⟩ := hit.guard
  obtain ⟨lo, hi, _⟩ := Advance.scan ring.index inv yes
  refine ⟨y, hit.pick, ⟨g, accepted⟩, ?_, lo, hi⟩
  cases first
  · simp only [start, Bool.false_eq_true, ite_false, ite_eq_right hit.pick.nonzero]
    exact hit.path
  · obtain ⟨_, r, run, ra, guard, idx, post, text, map, trail⟩ :=
      Gate.returned (Issue.guard p.armed.code) p.armed.sp hit.pick
    have ok : Gate.Accepted (exec1 .ret r) y c.owner := ⟨text,map,guard,idx,post,trail⟩
    have span : Advance.Span (22+16*c.probes+1) (.native 0 (Scheduler.enter .probe x))
        (.gate (Gate.entry (exec1 .ret r))) :=
      Advance.called (site := .probe) p.armed.sp ring.toTable run ra
    rw [show cost true c = 22+16*c.probes+1+17 by simp only [cost, ite_true]; omega]
    exact span.thenRoute (Advance.guard_path ok)

theorem Selection.cost {first x y c} (p : Selection first x y c) :
    56 ≤ Circulate.cost first c ∧ Circulate.cost first c ≤ 299 := by
  obtain ⟨lo, hi⟩ := p.probes
  unfold Circulate.cost
  split <;> omega

#print axioms Boundary.select
#print axioms Selection.cost

end FormLang.Architecture.ServiceResidentWitnessElf.Circulate
