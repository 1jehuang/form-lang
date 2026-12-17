import FormLang.Architecture.ServiceResidentWeaveClock
import FormLang.Architecture.ServiceResidentWeaveCuts

namespace FormLang.Architecture.ServiceResidentWitnessElf.Weave
open Backend.X64
open Sys.KService (Request)
open Sys.X86Trap (St)
open BootByteWalk (Bytes)
open ServicePilotLiveDecode (bytes)
open ServicePilotLoadedText (decodeAt)
open ServicePilotInvokeSafety (SafeCall entryState)
open ServicePilotTickRound (Pattern)
open ServicePilotTickSwitch (Tick Switch)
open ServicePilotTickSync (Sync)
open ServicePilotTickCold (Fresh)
open ServicePilotTickPoint (Point Inactive)
open ServicePilotWitnessElf (pilot)
open ServicePilotLoadedRun (load)
open ServicePilotPrefixTimer (view entry)
open ServiceResidentDma (reserved)
open Preemption (Device)
open Fence (Outside Alike Probes)
open Interrupt (Mark Line Change Track Cut Visit Observed Sound Located)
open Burst (put)

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {a h : Mark} {i j : Nat} {tick : Tick}

/-- Locate by occurrence, even when IRQs share an instruction offset. -/
theorem Play.event {ps ds} (r : Play ram s a ps h ds)
    (idx : (log a.index ps)[j]? = some (i,tick)) :
    ∃ ls rs x y pre post, ps = ls ++ (.irq tick :: rs) ∧ count ls = j ∧
      ds = pre ++ post ∧ Play ram s a ls x pre ∧ x.index = i ∧
      Step ram s x (.irq tick) y [] ∧ Play ram s y rs h post := by
  induction r generalizing j with
  | nil => simp [log] at idx
  | cons step tail ih =>
    cases step with
    | cpu run =>
      obtain ⟨ls, rs, x, y, pre, post, rfl, n, rfl, l, pos, irq, r⟩ := ih (j := j) idx
      exact ⟨.cpu :: ls, rs, x, y, pre, post, rfl, n, rfl, .cons (.cpu run) l, pos, irq, r⟩
    | io req =>
      obtain ⟨ls, rs, x, y, pre, post, rfl, n, rfl, l, pos, irq, r⟩ := ih (j := j) idx
      exact ⟨.io req :: ls, rs, x, y, _, post, rfl, n, rfl, .cons (.io _ req) l, pos, irq, r⟩
    | irq paid cont sw =>
      cases j with
      | zero =>
        simp only [log, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at idx
        obtain ⟨rfl, rfl⟩ := idx
        exact ⟨[], _, _, _, [], _, rfl, rfl, rfl, .nil _, rfl, .irq paid cont sw, tail⟩
      | succ j =>
        obtain ⟨ls, rs, x, y, pre, post, rfl, n, rfl, l, pos, irq, r⟩ := ih (j := j) idx
        exact ⟨.irq _ :: ls, rs, x, y, pre, post, rfl, congrArg Nat.succ n, rfl,
          .cons (.irq paid cont sw) l, pos, irq, r⟩

#print axioms Play.event

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
