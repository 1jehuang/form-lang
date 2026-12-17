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

variable {ram : Bytes} {s : ServicePilotHistory.Setup} {q : Request} {u : St}
  {c next z o : XSt} {b n : Nat} {a h : Mark} {cl : SafeCall ram s c q next b u z o n}

private theorem cpuSpan (p : Line a h) :
    ∃ ps, Play ram s a ps h [] ∧ log a.index ps = [] ∧
      a.index + ticks ps = h.index ∧ requests ps = [] := by
  generalize hd : h.index - a.index = d
  induction d generalizing a with
  | zero =>
    cases Burst.stationary p hd
    exact ⟨[], .nil _, rfl, rfl, rfl⟩
  | succ d ih =>
    obtain ⟨e, pre, idx, run, rest⟩ := Burst.unroll p (by omega)
    obtain ⟨ps, path, lg, time, req⟩ := ih rest (by omega)
    have step : Step ram s a .cpu e [] := by
      have eq : Mark.mk a.restore e.pc e.cpu (a.index+1) a.credit = e := by
        rw [← pre.restore, ← pre.credit, ← idx]
      exact eq ▸ Step.cpu run
    refine ⟨.cpu :: ps, .cons step path, ?_, ?_, req⟩
    · rw [log, ← idx, lg]
    · rw [ticks]; omega

private theorem replay {ts} (r : Track cl a ts h) :
    ∃ ps, Play ram s a ps h [] ∧ log a.index ps = ts ∧
      a.index + ticks ps = h.index ∧ requests ps = [] := by
  induction r with
  | done p => exact cpuSpan p
  | @tick a h l e t ts p jump _ ih =>
    obtain ⟨ps, path, lg, time, req⟩ := cpuSpan (ram := ram) (s := s) p
    obtain ⟨qs, tail, trace, clock, empty⟩ := ih
    have gate : Step ram s h (.irq t) l [] := by
      have eq : Mark.mk l.restore h.pc l.cpu h.index l.credit = l := by
        rw [← jump.address, ← jump.same]
      exact eq ▸ Step.irq jump.debit jump.left jump.switched
    refine ⟨ps ++ .irq t :: qs, path.append (.cons gate tail), ?_, ?_, ?_⟩
    · simp only [log_append, lg, List.nil_append, time, log, ← jump.same, trace]
    · rw [ticks_append, show ticks (.irq t :: qs) = ticks qs from rfl, ← Nat.add_assoc, time, ← jump.same, clock]
    · simp [requests_append, requests, req, empty]

theorem record {ts} (r : Track cl a ts h) :
    ∃ ps, Play ram s a ps h [] ∧ log a.index ps = ts ∧
      ticks ps = h.index - a.index ∧ requests ps = [] := by
  obtain ⟨ps, path, lg, time, req⟩ := replay r
  exact ⟨ps, path, lg, by omega, req⟩

#print axioms record

end FormLang.Architecture.ServiceResidentWitnessElf.Weave
